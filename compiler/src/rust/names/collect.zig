const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const defs = @import("defs.zig");
const attrs = @import("attrs.zig");
const tt = @import("tt.zig");
const Dir = @import("modules.zig").Dir;
const Crate = @import("crate.zig").Crate;
const Def = ids.Def;
const Place = defs.Place;
const Symbol = ids.Symbol;
const List = std.ArrayList;
const Vis = defs.Visibility;
const Context = struct {
    parent: Def,
    scope: Def,
    dir: Dir,
    depth: u32 = 0,
    macro_depth: u32 = 0,
};
const Snapshot = Crate.Snapshot;
const Gate = @import("builtin/attributes.zig").Gate;
const Guarded = struct { snapshot: Snapshot, ctx: Context, place: Place, gate: Gate };
const Pending = struct { snapshot: Snapshot, ctx: Context, place: Place, segments: []const Symbol, global: bool };
const Shadow = struct { name: Symbol, previous: ?Def };

pub fn run(c: *Crate, p: Place, items: tree.List) !void {
    var w: Walk = .{ .c = c };
    const root = c.table.root;
    try w.list(.{ .parent = root, .scope = root, .dir = Dir.root(c.options.file) }, p.buffer, items);
    try settle(&w);
}

fn settle(w: *Walk) anyerror!void {
    const c = w.c;
    var guard_rounds: u32 = 0;
    while (true) {
        try c.table.solve();
        if (w.prelude) |at| {
            if (c.table.imported(at)) |r| if (r.res == .def) {
                c.table.prelude = r.res.def;
            };
        }
        var progress = false;
        const n = w.pending.items.len;
        for (0..n) |i| {
            const call = w.pending.items[i] orelse continue;
            const x = c.ast(call.place.buffer).as(.item_macro_call, call.place.node);
            const res = macroPath(c, call.ctx.scope, call.place, x.path, call.segments, call.global) orelse continue;
            if (res.unresolved != 0) continue;
            w.pending.items[i] = null;
            // Reopen only the lexical history visible when this call was queued.
            const saved = c.current.parent;
            defer c.current.parent = saved;
            try c.reopen(call.snapshot);
            try w.expand(call, res.res.def);
            progress = true;
        }
        if (progress) continue;
        // Bound chains of mutually guarded declarations like recursive macro calls.
        if (guard_rounds == 128) {
            for (w.guarded.items) |slot| if (slot) |g| try c.fault(g.place, .recursion_limit, "cfg_accessible");
            w.guarded.clearRetainingCapacity();
            break;
        }
        guard_rounds += 1;
        const count = w.guarded.items.len;
        for (0..count) |i| {
            const g = w.guarded.items[i] orelse continue;
            if (!g.gate.ready(c)) continue;
            w.guarded.items[i] = null;
            const saved = c.current.parent;
            defer c.current.parent = saved;
            try c.reopen(g.snapshot);
            try w.item(g.ctx, g.place);
            progress = true;
        }
        if (!progress) break;
    }
    for (w.guarded.items) |slot| if (slot) |g| try g.gate.reject(c, g.place);
    for (c.builtins.checked..c.rows.len) |i| try attrs.finish(c, try Def.init(c.options.id, @intCast(i)));
    try @import("builtin.zig").attributes(c, w);
    for (w.pending.items) |opt| if (opt) |call| {
        const x = c.ast(call.place.buffer).as(.item_macro_call, call.place.node);
        try c.record(.{ .buffer = call.place.buffer, .node = x.path }, .{ .res = .err });
        try c.fault(call.place, .gap, c.text(call.segments[call.segments.len - 1]));
    };
}
const Site = struct { def: Def, name: Symbol, context: ids.Context };

pub fn localSite(c: *const Crate, ctx: ids.Context) ?Site {
    if (ctx == .root or @backingInt(ctx) > c.contexts.items.len) return null;
    const def = c.contexts.items[@backingInt(ctx) - 1];
    if (def.owner() != c.options.id) return null;
    const row = c.row(def);
    const place = row.place;
    const t = c.ast(place.buffer);
    if (t.tag(place.node) != .item_macro_rules) return null;
    const tok = t.as(.item_macro_rules, place.node).name;
    return .{ .def = def, .name = row.name, .context = c.view(place.buffer).tokens.context(@backingInt(tok)) };
}

pub fn declaration(tag: tree.Tag) bool {
    return switch (tag) {
        .stmt_let, .stmt_expr, .stmt_empty, .stmt_macro, .item_macro_call => false,
        else => true,
    };
}

pub fn block(c: *Crate, owner: Def, at: Place, list: tree.List) !Def {
    const buf = at.buffer;
    for (c.ast(buf).list(list)) |n| {
        if (declaration(c.ast(buf).tag(n))) break;
    } else return owner;
    // A macro can emit another function containing the same invocation.
    // The late queue resets its walk depth at each function.
    var depth: u32 = 0;
    var source = buf;
    while (c.sources()[@backingInt(source)].from == .call) : (depth += 1) {
        if (depth >= (c.builtins.attributes.recursion_limit orelse 128)) {
            try c.fault(at, .recursion_limit, "block item expansion");
            return owner;
        }
        source = c.sources()[@backingInt(source)].from.call.buffer;
    }
    const outer = c.scope(owner);
    const d = try c.add(.{ .kind = .module, .name = .empty, .parent = owner, .place = at, .vis = .{ .restricted = outer } }, .{});
    try c.table.block(d, outer);
    const ctx: Context = .{ .parent = d, .scope = d, .dir = Dir.root(c.sources()[@backingInt(source)].from.file) };
    var w: Walk = .{ .c = c, .boundary = d };
    for (0..list.len) |i| {
        const n = c.ast(buf).list(list)[i];
        if (declaration(c.ast(buf).tag(n))) try w.item(ctx, .{ .buffer = buf, .node = n });
    }
    try settle(&w);
    return d;
}

const Walk = struct {
    boundary: Def = .none,
    c: *Crate,
    prelude: ?Place = null,
    guarded: List(?Guarded) = .empty,
    pending: List(?Pending) = .empty,
    changes: List(Shadow) = .empty,

    fn lookup(w: *Walk, name: Symbol) ?Def {
        return w.c.atSite(w.boundary, name, w.c.current);
    }

    fn list(w: *Walk, ctx: Context, b: ids.Buffer, l: tree.List) anyerror!void {
        for (0..l.len) |i| try w.item(ctx, .{ .buffer = b, .node = w.c.ast(b).list(l)[i] });
    }
    fn visibility(w: *Walk, ctx: Context, p: Place, n: tree.Index) !Vis {
        const c = w.c;
        if (n == .none) return .{ .restricted = ctx.scope };
        const vis = c.ast(p.buffer).as(.visibility, n);
        switch (vis.kind) {
            .public => return .public,
            .crate => return .{ .restricted = c.table.root },
            .self => return .{ .restricted = ctx.scope },
            .super => if (ctx.scope != c.table.root) return .{ .restricted = c.scope(c.row(ctx.scope).parent) },
            .in_path => {
                const at = Place{ .buffer = p.buffer, .node = vis.path };
                const r = try c.resolvePath(ctx.parent, at, .types, null);
                try c.record(at, r);
                if (r.res == .def and c.row(r.res.def).kind == .module) return .{ .restricted = r.res.def };
            },
        }
        try c.fault(p, .private, "invalid visibility");
        return .{ .restricted = ctx.scope };
    }
    fn item(w: *Walk, ctx: Context, p: Place) anyerror!void {
        const c = w.c;
        if (ctx.depth >= 512) return c.fault(p, .recursion_limit, "module or expansion");
        const node = c.ast(p.buffer).get(p.node);
        var name: Symbol = .empty;
        var vis_node: tree.Index = .none;
        var attrs_list: tree.List = .{};
        var generics: tree.Index = .none;
        switch (node) {
            inline else => |x| {
                const T = @TypeOf(x);
                if (@hasField(T, "attrs")) attrs_list = x.attrs;
                if (@hasField(T, "vis")) vis_node = x.vis;
                if (@hasField(T, "generics")) generics = x.generics;
                if (@hasField(T, "name")) {
                    if (@TypeOf(x.name) == tree.Token) name = c.symbol(p, x.name) else if (x.name.unwrap()) |tok| {
                        name = c.symbol(p, tok);
                    }
                }
            },
        }
        var gate: ?Gate = null;
        var m = try attrs.readIn(c, p, attrs_list, ctx.scope, &gate) orelse {
            if (gate) |g| return w.guarded.append(c.a, .{ .snapshot = c.current, .ctx = ctx, .place = p, .gate = g });
            return c.inactive.put(c.a, p, {});
        };
        for (m.places) |at| if (c.proc(at)) |tokens| {
            try w.output(ctx, at, tokens);
            if (c.provided.get(at).?.derive_helpers != null) continue;
            const tr = c.ast(at.buffer);
            if (tr.tag(at.node) == .attr) {
                const attr = tr.as(.attr, at.node);
                const s = c.view(at.buffer).word(@backingInt(tr.token(attr.path)));
                if (!std.mem.eql(u8, s, "derive") and !std.mem.eql(u8, s, "derive_const")) return;
            }
        };
        const parent = c.row(ctx.parent);
        const assoc = parent.kind == .impl or parent.kind == .trait;
        const vis = if (parent.kind == .enum_ or parent.kind == .trait or parent.kind == .variant) parent.vis else try w.visibility(ctx, p, vis_node);
        const kind: defs.Kind = switch (node) {
            .item_mod => .module,
            .item_struct => .struct_,
            .item_enum => .enum_,
            .item_union => .union_,
            .item_trait => .trait,
            .item_trait_alias => .trait_alias,
            .item_impl => .impl,
            .item_foreign_mod => .foreign_mod,
            .item_static => .static,
            .item_extern_crate => .extern_crate,
            .item_use => .use,
            .item_global_asm => .global_asm,
            .item_macro_rules, .item_macro => .macro,
            .item_fn => if (assoc) .assoc_fn else .fn_,
            .item_const => if (assoc) .assoc_const else .const_,
            .item_type => if (assoc) .assoc_type else if (parent.kind == .foreign_mod) .foreign_type else .type_alias,
            .variant => .variant,
            .field => .field,
            .param_lifetime => .param_lifetime,
            .param_const => .param_const,
            .param_type => .param_type,
            .item_macro_call => |x| {
                if (c.proc(p)) |tokens| return w.output(ctx, p, tokens);
                const path = c.ast(p.buffer).as(.path, x.path);
                if (path.segments.len == 0) return c.fault(p, .syntax, "empty macro path");
                const seg = c.segments(.{ .buffer = p.buffer, .node = x.path }, try c.a.alloc(Symbol, path.segments.len));
                const call: Pending = .{ .snapshot = c.current, .ctx = ctx, .place = p, .segments = seg, .global = path.global == .yes };
                if (seg.len == 1 and !call.global and !isOpaque(c, p, x.path)) {
                    if (w.lookup(seg[0])) |d| return w.expand(call, d);
                    // A late block starts after the module's textual scope closed.
                    if (w.boundary != Def.none) if (c.textual(w.boundary, seg[0])) |d| return w.expand(call, d);
                }
                return w.pending.append(c.a, call);
            },
            else => return c.fault(p, .gap, @tagName(node)),
        };
        var sub = ctx;
        var module_buf = p.buffer;
        var module_items: tree.List = .{};
        if (node == .item_mod) {
            const x = node.item_mod;
            const child = ctx.dir.child(c.a, c.text(name), m.path, x.inline_ == .inline_, c.options.read) catch |err| return c.fault(p, if (err == error.AmbiguousModuleFile) .ambiguous else .missing_file, @errorName(err));

            sub.dir = child.dir;

            if (child.source) |src| {
                const v = tt.lex(c.a, c.symbols, src, c.options.edition) catch |err| return c.fault(p, .syntax, @errorName(err));
                const file = try c.parse(v, src, .{ .file = child.file.? }, .file);
                if (c.ast(file.buffer).tag(file.node) != .root) return c.fault(p, .syntax, "module root");
                const root = c.ast(file.buffer).as(.root, file.node);
                const inner = try attrs.read(c, file, root.attrs) orelse return c.inactive.put(c.a, p, {});
                m.macro_use = m.macro_use or inner.macro_use;
                module_buf = file.buffer;
                module_items = root.items;
            } else module_items = x.items;
        }

        const d = try c.add(.{ .kind = kind, .name = name, .parent = ctx.parent, .place = p, .vis = vis }, m);
        sub.parent = d;
        sub.depth += 1;
        const scope = if (parent.kind == .enum_ or parent.kind == .trait) ctx.parent else ctx.scope;
        switch (kind) {
            .module, .trait, .enum_ => {
                try c.table.module(d, ctx.scope);
                if (kind != .module) c.table.associated(d);
                try c.table.define(scope, .types, name, d, vis);
            },
            .struct_, .union_, .variant, .type_alias, .trait_alias, .foreign_type => try c.table.define(scope, .types, name, d, vis),
            .fn_, .static, .const_ => try c.table.define(scope, .values, name, d, vis),
            .assoc_type, .assoc_fn, .assoc_const => if (parent.kind == .trait) try c.table.define(scope, if (kind == .assoc_type) .types else .values, name, d, vis),
            .param_lifetime, .param_const, .param_type => try c.params.put(c.a, .{ .owner = ctx.parent, .name = name }, d),
            .macro => {
                if (node == .item_macro) try c.table.define(scope, .macros, name, d, vis) else {
                    try w.changes.append(c.a, .{ .name = name, .previous = w.lookup(name) });
                    try c.mark(w.boundary, name, d);
                    if (m.macro_export) try c.table.define(c.table.root, .macros, name, d, .public);
                }
            },
            .use, .extern_crate, .field, .foreign_mod, .impl, .global_asm => {},
            .param_impl, .closure, .anon_const, .opaque_type, .constructor => unreachable,
        }
        if (generics != .none) try w.list(sub, p.buffer, c.ast(p.buffer).as(.generics, generics).params);
        switch (node) {
            .item_use => |x| {
                const at: Place = .{ .buffer = p.buffer, .node = x.tree };
                if (m.prelude_import) w.prelude = at;
                try w.useTree(ctx.scope, at, vis, &.{}, false, 0);
            },
            .item_extern_crate => |x| {
                const target = try c.externalCrate(name) orelse return c.fault(p, .unresolved_import, c.text(name));
                const alias = if (x.rename.unwrap()) |tok| c.symbol(p, tok) else name;
                try c.table.define(scope, .types, alias, target, vis);
                if (scope == c.table.root and alias != c.table.underscore) try c.table.external(alias, target);
                if ((m.macro_use or m.macro_names.items.len != 0) and scope != c.table.root)
                    return c.fault(p, .invalid_attribute, "macro_use");
                for (m.macro_names.items) |sym| {
                    const r = c.lookup(target, .macros, sym) orelse {
                        try c.fault(p, .unresolved_import, c.text(sym));
                        continue;
                    };
                    try c.table.macro_imports.put(c.a, sym, r.def);
                }
                if (m.macro_use) for (c.table.names(target)) |key| {
                    if (key.ns == .macros) if (c.lookup(target, .macros, key.name)) |r| try c.table.macro_imports.put(c.a, key.name, r.def);
                };
            },
            .item_mod => {
                sub.scope = d;
                const mark = w.changes.items.len;
                try w.list(sub, module_buf, module_items);
                if (!m.macro_use) while (w.changes.items.len > mark) {
                    const change = w.changes.pop().?;
                    try c.mark(w.boundary, change.name, change.previous);
                };
            },
            inline .item_impl, .item_trait, .item_foreign_mod => |x| try w.list(sub, p.buffer, x.items),
            .item_enum => |x| try w.list(sub, p.buffer, x.variants),
            inline .item_struct, .item_union, .variant => |x| {
                const data = c.ast(p.buffer).get(x.data);
                if (data == .data_unit or data == .data_tuple) {
                    const ctor = try c.add(.{ .kind = .constructor, .name = name, .parent = d, .place = p, .vis = vis }, .{});
                    try c.table.define(scope, .values, name, ctor, vis);
                }
                switch (data) {
                    inline .data_record, .data_tuple => |f| try w.list(sub, p.buffer, f.fields),
                    .data_unit => {},
                    else => try c.fault(p, .syntax, "invalid fields"),
                }
            },
            else => {},
        }
    }
    fn useTree(w: *Walk, scope: Def, p: Place, vis: Vis, prefix: []const Symbol, global: bool, depth: u32) anyerror!void {
        const c = w.c;
        if (depth >= 128) return c.fault(p, .recursion_limit, "nested import");
        const t = c.ast(p.buffer);
        const u = t.as(.use_tree, p.node);
        var path = prefix;
        var absolute = global;
        if (u.prefix != .none) {
            const q = t.as(.path, u.prefix);
            const buf = try c.a.alloc(Symbol, prefix.len + q.segments.len);
            @memcpy(buf[0..prefix.len], prefix);
            _ = c.segments(.{ .buffer = p.buffer, .node = u.prefix }, buf[prefix.len..]);
            path = buf;
            absolute = absolute or q.global == .yes;
        }
        if (u.kind == .nested) {
            for (t.list(u.children)) |n| try w.useTree(scope, .{ .buffer = p.buffer, .node = n }, vis, path, absolute, depth + 1);
        } else {
            var request: @import("imports.zig").Use = .{ .scope = scope, .path = path, .global = absolute, .glob = u.kind == .glob, .alias = if (u.rename.unwrap()) |tok| c.symbol(p, tok) else null, .vis = vis, .place = p, .token = t.token(p.node) };
            if (!absolute and !request.glob and path.len == 1) {
                if (w.lookup(path[0])) |d| {
                    request.textual = .{ .def = d, .vis = if (c.metadata.items[d.index].macro_export) .public else .{ .restricted = c.table.root } };
                }
            }
            try c.table.add(request);
        }
    }
    pub fn derived(w: *Walk, scope: Def, at: Place, tokens: @import("../syntax/tokens.zig").Tokens) !void {
        try w.output(.{ .parent = scope, .scope = scope, .dir = Dir.root(w.c.options.file) }, at, tokens);
    }
    fn output(w: *Walk, ctx: Context, p: Place, tokens: @import("../syntax/tokens.zig").Tokens) anyerror!void {
        const c = w.c;
        if (ctx.macro_depth >= (c.builtins.attributes.recursion_limit orelse 128)) return c.fault(p, .recursion_limit, "item macro call");
        const v = tt.index(c.a, c.symbols, tokens, @fromBackingInt(0)) catch |err| return c.fault(p, .syntax, @errorName(err));
        const kind = c.row(ctx.parent).kind;
        const out = try c.parse(v, "", .{ .call = p }, switch (kind) {
            .trait => .trait_items,
            .impl => .impl_items,
            .foreign_mod => .foreign_items,
            else => .items,
        });
        const t = c.ast(out.buffer);
        if (t.tag(out.node) != .root) return c.fault(p, .gap, "item expansion root");
        var sub = ctx;
        sub.depth += 1;
        sub.macro_depth += 1;
        try w.list(sub, out.buffer, t.as(.root, out.node).items);
    }
    fn expand(w: *Walk, call: Pending, d: Def) anyerror!void {
        const c = w.c;
        const p = call.place;
        const x = c.ast(p.buffer).as(.item_macro_call, p.node);
        try c.record(.{ .buffer = p.buffer, .node = x.path }, .{ .res = .{ .def = d } });
        const tokens = try checked(c, d, p, x.args, call.ctx.scope) orelse return;
        try w.output(call.ctx, p, tokens);
    }
};
fn checked(c: *Crate, d: Def, p: Place, args: tree.Range, scope: Def) !?@import("../syntax/tokens.zig").Tokens {
    return invoke(c, d, p, args, scope) catch |err| {
        if (err == error.OutOfMemory) return err;
        if (err == error.BuiltinReported) return null;
        try c.fault(p, switch (err) {
            error.Ambiguous => .ambiguous,
            error.NoRuleMatched => .no_rule_matched,
            else => .gap,
        }, try std.fmt.allocPrint(c.a, "{s}: {s}", .{ c.text(c.row(d).name), @errorName(err) }));
        return null;
    };
}
fn invoke(c: *Crate, d: Def, p: Place, args: tree.Range, scope: Def) !@import("../syntax/tokens.zig").Tokens {
    try @import("builtin/special.zig").trace(c, p, d);
    const h = c.home(d);
    const r = c.row(d);
    const m = h.metadata.items[d.index];
    const raw_first = @backingInt(args.start);
    const raw_last = @backingInt(args.end);
    if (m.builtin) |key| {
        const builtin = @import("builtin.zig");
        const name = c.text(if (key == .empty) r.name else key);
        return builtin.expand(c, h, scope, name, p, raw_first, raw_last);
    }
    return declarative(c, d, c.view(p.buffer), raw_first, raw_last);
}

pub fn declarative(c: *Crate, d: Def, source: tt.View, raw_first: u32, raw_last: u32) !@import("../syntax/tokens.zig").Tokens {
    const h = c.home(d);
    const r = c.row(d);
    const normalized = try tt.macroInput(c.a, source, raw_first, raw_last);
    const input = normalized.view;
    const first = normalized.start;
    const last = normalized.end;
    const v = h.view(r.place.buffer);
    const node = h.ast(r.place.buffer).get(r.place.node);
    const body = switch (node) {
        .item_macro_rules => |x| x.body,
        .item_macro => |x| x.body,
        else => return error.NotDeclarativeMacro,
    };
    var i = @backingInt(body.start);
    var end = @backingInt(body.end);
    const tags = v.tokens.tags;
    const single = node == .item_macro and tags[i] == .l_paren;
    if (node == .item_macro and !single) {
        end = v.mate[i];
        i += 1;
    }
    while (i < end) {
        const close = v.mate[i];
        if (close <= i or close >= end) return error.InvalidMatcher;
        const rhs = close + 1 + @as(u32, if (single) 0 else 1);
        if (rhs >= end or (!single and tags[close + 1] != .fat_arrow) or v.mate[rhs] <= rhs or v.mate[rhs] >= end) return error.InvalidTemplate;
        const key: Crate.Arm = .{ .def = d, .at = i };
        const matcher = c.matchers.get(key) orelse blk: {
            const compiled = try @import("match.zig").compile(c.a, v, i + 1, close);
            try c.matchers.put(c.a, key, compiled);
            break :blk compiled;
        };
        if (try matcher.match(c.a, input, first, last, @import("../syntax/parse.zig").parse)) |caps| {
            try c.contexts.append(c.a, d);
            const mark: ids.Context = @fromBackingInt(@as(u32, @intCast(c.contexts.items.len)));
            const mode = transparency(c, d);
            const caller = source.tokens.context(raw_first -| 1);
            return @import("transcribe.zig").marked(c.a, v, rhs + 1, v.mate[rhs], input, caps, .{
                .context = if (mode == .transparent) caller else mark,
                .crate_keyword = if (mode == .@"opaque") mark else .root,
                .dollar_crate = mark,
            });
        }
        i = v.mate[rhs] + 1;
        if (i < end and (tags[i] == .semi or tags[i] == .comma)) i += 1;
    }
    return error.NoRuleMatched;
}

fn macroMark(c: *Crate, p: Place, n: tree.Index) ?Def {
    const t = c.ast(p.buffer);
    const tok = t.token(t.list(t.as(.path, n).segments)[0]);
    return definition(c, c.view(p.buffer).tokens.context(@backingInt(tok)));
}

pub fn definition(c: *Crate, context: ids.Context) ?Def {
    const ctx = @backingInt(context);
    return if (ctx != 0 and ctx <= c.contexts.items.len) c.contexts.items[ctx - 1] else null;
}

fn isOpaque(c: *Crate, p: Place, n: tree.Index) bool {
    return opaqueMark(c, macroMark(c, p, n));
}

pub fn transparency(c: *const Crate, d: Def) attrs.Transparency {
    const at = c.row(d).place;
    const h = c.home(d);
    return h.metadata.items[d.index].transparency orelse if (h.ast(at.buffer).tag(at.node) == .item_macro) .@"opaque" else .semiopaque;
}

pub fn opaqueMark(c: *Crate, site: ?Def) bool {
    const d = site orelse return false;
    return c.home(d).metadata.items[d.index].local_inner_macros or transparency(c, d) == .@"opaque";
}

fn macroPath(c: *Crate, scope: Def, p: Place, n: tree.Index, seg: []const Symbol, global: bool) ?defs.Partial {
    return bangPath(c, scope, macroMark(c, p, n), seg, global);
}

// local_inner_macros prefixes only template-authored, unqualified bang calls.
pub fn bangPath(c: *Crate, scope: Def, site: ?Def, seg: []const Symbol, global: bool) ?defs.Partial {
    if (!global and seg.len == 1) {
        if (site) |d| {
            const h = c.home(d);
            if (h.metadata.items[d.index].local_inner_macros)
                return c.table.fromRoot(scope, h.table.root, .macros, &.{ c.table.crate_kw, seg[0] });
        }
    }
    return markedPath(c, scope, site, seg, global);
}

pub fn markedPath(c: *Crate, scope: Def, site: ?Def, seg: []const Symbol, global: bool) ?defs.Partial {
    if (site) |d| {
        const h = c.home(d);
        if (seg[0] == c.table.crate_kw) return c.table.fromRoot(scope, h.table.root, .macros, seg);
        if (transparency(c, d) == .@"opaque") return h.table.resolve(h.scope(d), .macros, seg, global);
    }
    return c.table.resolve(scope, .macros, seg, global);
}

pub fn expandBody(c: *Crate, owner: Def, local: ?Def, p: Place, n: tree.Index, args: tree.Range, kind: @import("../syntax/entry.zig").Entry) !void {
    const t = c.ast(p.buffer);
    const path = Place{ .buffer = p.buffer, .node = n };
    const q = t.as(.path, n);
    if (q.segments.len == 0) return c.fault(p, .syntax, "empty macro path");
    var small: [16]Symbol = undefined;
    const seg = c.segments(path, if (q.segments.len <= small.len) &small else try c.a.alloc(Symbol, q.segments.len));
    const tokens = c.proc(p) orelse blk: {
        var target: ?Def = if (seg.len == 1 and q.global == .no and !isOpaque(c, p, n)) local orelse c.textual(owner, seg[0]) else null;
        if (target == null) {
            if (macroPath(c, c.scope(owner), p, n, seg, q.global == .yes)) |r| {
                if (r.unresolved == 0) target = r.res.def;
            }
        }
        const d = target orelse {
            try c.record(path, .{ .res = .err });
            return c.fault(p, .gap, c.text(seg[seg.len - 1]));
        };
        try c.record(path, .{ .res = .{ .def = d } });
        break :blk try checked(c, d, p, args, owner) orelse return;
    };
    const v = tt.index(c.a, c.symbols, tokens, @fromBackingInt(0)) catch |err| return c.fault(p, .syntax, @errorName(err));
    _ = try c.parse(v, "", .{ .call = p }, kind);
}

test "rust.names block items hoist, preserve generic and module scope and stay private" {
    const front = @import("crate.zig");
    const A = std.mem.Allocator;
    const Str = []const u8;
    const fixture = struct {
        fn read(_: A, _: Str) anyerror!Str {
            return
            \\#![blaze::arbitrary_ints]
            \\mod outer {
            \\    struct Inner(*const Self, u24, i3);
            \\    pub struct A;
            \\    pub use u8 as Byte;
            \\    enum Choice { First }
            \\    fn sized<const N: usize>() {}
            \\    macro_rules! accept { ($e:expr) => { $e } }
            \\    macro_rules! send { ($n:literal) => { accept!(sized::<$n>()) } }
            \\    fn nested() { send!(4); }
            \\    fn make(b: Byte) -> Choice { Choice::from(b) }
            \\    macro_rules! declare { ($( $v:vis struct $n:ident; )+) => { $( $v struct $n; )+ } }
            \\    pub(crate) use declare;
            \\    self::declare!(pub struct Extra;);
            \\    macro_rules! via { () => { declare!(struct Early;); fn delayed(){ accept!(1); } } }
            \\    pub(crate) use via;
            \\    self::via!();
            \\    macro_rules! declare { () => {} }
            \\    type Check = Early;
            \\    fn f<T>(x: T) {
            \\        macro_rules! capture { () => { x } }
            \\        let captured = capture!();
            \\        let y: T = x;
            \\        let k: Local = build(self::A);
            \\        struct Local(Alias);
            \\        use self::A as Alias;
            \\        macro_rules! make { () => { Local(A) } }
            \\        fn build(_: Alias) -> Local { make!() }
            \\        { const N: u8 = 1; let n = N; let z = make!(); }
            \\        extern "C" { fn run(a: Alias); }
            \\        unsafe { run(A); }
            \\    }
            \\}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(front.Symbols);
    try syms.init(a);
    const c = try front.build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "sample", .file = "lib.rs", .read = fixture.read, .edition = .rust2021 });
    for (c.faults()) |f| std.debug.print("{s} {s}\n", .{ @tagName(f.code), f.text });
    try std.testing.expectEqual(0, c.faults().len);
    const outer = c.table.resolve(c.table.root, .types, &.{try c.intern("outer")}, false).?.res.def;
    try std.testing.expect(c.table.resolve(outer, .types, &.{try c.intern("Local")}, false) == null);
    try std.testing.expectEqual(10, c.sources().len);
}

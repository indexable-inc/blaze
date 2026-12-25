//! Prints a syntax tree as Rust source. The text parses back to the same tree.
//! With `edits`, a node prints as what the edit makes of it.
//! With a crate, a local macro call prints as its output, `mod x;` as the file's
//! items, a dependency as a module, and cfg'd-out nodes not at all: one file that
//! needs neither the package nor its macros.
const std = @import("std");
const edition = @import("../rust/edition.zig");
const t = @import("../rust/syntax/tree.zig");
const tt = @import("../rust/names/tt.zig");
const names = @import("../rust/names/crate.zig");
const defs = @import("../rust/names/defs.zig");
const ids = @import("../rust/ids.zig");
const Tag = @import("../rust/syntax/tokens.zig").Tag;
const A = std.mem.Allocator;
const S = []const u8;
const I = t.Index;
const mem = std.mem;

const is_const = "is_const";
const is_unsafe = "is_unsafe";
const const_word = "const";
const unsafe_word = "unsafe";
const mut_word = "mut ";

/// What becomes of a node. `child` prints its n-th child of the same class.
pub const Edit = union(enum) { keep, drop, text: S, child: I };

/// The crates that become one file, and where each is found in it.
pub const Flat = struct {
    /// Crates below this number stay crates: the pinned library.
    base: usize,
    root: ids.Crate,
    /// Module path of each crate number above `base`.
    paths: []const S,
    owners: *const std.AutoHashMapUnmanaged(defs.Place, ids.Def),
    crate: *const names.Crate,
    /// Every crate above `base`.
    crates: []const *const names.Crate,

    fn home(f: Flat, c: ids.Crate) ?S {
        const i = @backingInt(c);
        return if (i < f.base) null else f.paths[i - f.base];
    }
};

const Error = error{ OutOfMemory, WriteFailed, InvalidTree, UnprintableConstruct };

pub const Render = struct {
    a: A,
    out: std.ArrayList(u8) = .empty,
    tree: *const t.Tree,
    view: tt.View,
    buffer: ids.Buffer = @fromBackingInt(0),
    edits: ?[]const Edit = null,
    flat: ?Flat = null,
    /// Where the name of `want` landed.
    want: ?defs.Place = null,
    at: ?usize = null,
    depth: usize = 0,
    /// Bindings that a macro made, printed so far: raw tokens have no resolution.
    made: std.AutoHashMapUnmanaged(Made, void) = .empty,

    const Made = struct { name: ids.Symbol, context: ids.Context };

    pub fn init(a: A, tree: *const t.Tree, view: tt.View) Render {
        return .{ .a = a, .tree = tree, .view = view };
    }

    fn w(r: *Render, s: S) Error!void {
        try r.out.appendSlice(r.a, s);
    }

    fn line(r: *Render) Error!void {
        try r.w("\n");
        try r.out.appendNTimes(r.a, ' ', r.depth * 4);
    }

    fn word(r: *Render, tok: anytype) Error!void {
        const i: u32 = @backingInt(tok);
        if (r.view.tokens.tags[i] == .raw_ident) try r.w("r#");
        try r.w(r.view.word(i));
    }

    /// One name per expansion, or two macro locals with one spelling would meet.
    fn local(r: *Render, view: tt.View, tok: t.Token) Error!void {
        const i: u32 = @backingInt(tok);
        if (view.tokens.tags[i] == .raw_ident) try r.w("r#");
        try r.w(view.word(i));
        const ctx = view.tokens.context(i);
        if (ctx != .root) try r.w(try std.fmt.allocPrint(r.a, "_{d}", .{@backingInt(ctx)}));
    }

    fn madeName(r: *const Render, tok: t.Token) bool {
        return r.flat != null and r.view.tokens.context(@backingInt(tok)) != .root;
    }

    fn binding(r: *Render, n: I, tok: t.Token) Error!void {
        if (!r.madeName(tok)) return r.word(tok);
        // A constant or a unit struct keeps its name.
        if (r.flat.?.crate.path(.{ .buffer = r.buffer, .node = n })) |p| if (p.res != .local) return r.word(tok);
        const i: u32 = @backingInt(tok);
        try r.made.put(r.a, .{ .name = r.view.tokens.text.at(i), .context = r.view.tokens.context(i) }, {});
        try r.local(r.view, tok);
    }

    /// Prints a one-name path that means a binding which a macro made.
    fn madeBinding(r: *Render, n: I) Error!bool {
        const f = r.flat orelse return false;
        const res = f.crate.path(.{ .buffer = r.buffer, .node = n }) orelse return false;
        if (res.res != .local) return false;
        const p = res.res.local;
        const tree = f.crate.ast(p.buffer);
        if (tree.tag(p.node) != .pat_bind) return false;
        const tok = tree.as(.pat_bind, p.node).name;
        const view = f.crate.view(p.buffer);
        if (view.tokens.context(@backingInt(tok)) == .root) return false;
        try r.local(view, tok);
        return true;
    }

    fn name(r: *Render, n: I, tok: t.Token) Error!void {
        if (r.want) |p| {
            if (p.node == n and p.buffer == r.buffer) {
                r.at = r.out.items.len;
            }
        }
        try r.word(tok);
    }

    fn edit(r: *const Render, n: I) Edit {
        const e = r.edits orelse return .keep;
        return e[@backingInt(n)];
    }

    fn gone(r: *const Render, n: I) bool {
        if (n == .none or r.edit(n) == .drop) return true;
        const f = r.flat orelse return false;
        if (!f.crate.active(.{ .buffer = r.buffer, .node = n })) return true;
        return switch (r.tree.tag(n)) {
            .item_use => r.gone(r.tree.as(.item_use, n).tree),
            .use_tree => r.importsMacro(n),
            else => false,
        };
    }

    /// Its calls are printed as what they expand to, and a macro that is not
    /// exported has no path in the one module tree.
    fn importsMacro(r: *const Render, n: I) bool {
        const f = r.flat.?;
        if (r.tree.as(.use_tree, n).kind != .simple) return false;
        const res = f.crate.path(.{ .buffer = r.buffer, .node = n }) orelse return false;
        if (res.res != .def) return false;
        const i = @backingInt(res.res.def.owner());
        return i >= f.base and f.crates[i - f.base].row(res.res.def).kind == .macro;
    }

    fn list(r: *Render, l: t.List, sep: S) Error!void {
        var some = false;
        for (r.tree.list(l)) |n| {
            if (!r.gone(n)) {
                if (some) try r.w(sep);
                some = true;
                try r.node(n);
            }
        }
    }

    fn count(r: *const Render, l: t.List) usize {
        var n: usize = 0;
        for (r.tree.list(l)) |x| n += @intFromBool(!r.gone(x));
        return n;
    }

    /// A one-tuple keeps its comma.
    fn tuple(r: *Render, l: t.List) Error!void {
        try r.w("(");
        try r.list(l, ", ");
        if (r.count(l) == 1) try r.w(",");
        try r.w(")");
    }

    fn opt(r: *Render, before: S, n: I) Error!void {
        if (r.gone(n)) return;
        try r.w(before);
        try r.node(n);
    }

    fn optWord(r: *Render, tok: t.OptToken, after: S) Error!void {
        if (tok == .none) return;
        try r.word(tok);
        try r.w(after);
    }

    fn lines(r: *Render, l: t.List, end: S) Error!void {
        r.depth += 1;
        for (r.tree.list(l)) |n| {
            if (!r.gone(n)) {
                try r.line();
                try r.node(n);
                try r.w(end);
            }
        }
        r.depth -= 1;
        try r.line();
    }

    fn eq(r: *const Render, tok: t.Token, s: S) bool {
        return mem.eql(u8, r.view.word(@backingInt(tok)), s);
    }

    /// Tokens nobody parsed, with the crates in them renamed.
    fn range(r: *Render, x: t.Range) Error!void {
        const tags = r.view.tokens.tags;
        var last: Tag = .eof;
        for (@backingInt(x.start)..@backingInt(x.end)) |k| {
            const i: u32 = @intCast(k);
            const tag = tags[i];
            if (tag == .open_none or tag == .close_none or tag == .doc_outer or tag == .doc_inner) continue;
            // A lazy body has no expression nodes. Keep the distinction between
            // `x? ?` and `x ?? y`, and between `f "..."` and `f"..."`.
            const spaced = (last == .question and tag == .question) or
                (last == .ident and tag == .str_lit and r.eq(@fromBackingInt(i - 1), "f"));
            const glue = if (spaced and r.modes(i - 1)) r.view.tokens.touchesNext(i - 1) else switch (tag) {
                .comma, .semi, .dot, .r_paren, .r_bracket, .question => last != .comma,
                .colon_colon, .l_paren, .l_bracket => tt.ident(last) or
                    last == .bang or
                    last == .colon_colon or
                    last == .gt,
                .bang => tt.ident(last) and i + 1 < tags.len and tags[i + 1] != .eq,
                else => last == .l_paren or
                    last == .l_bracket or
                    last == .colon_colon or
                    last == .dot or
                    last == .dollar,
            };
            // `$` binds to a name; two other marks stay apart, as `> >=` must.
            if (last != .eof and !glue) try r.w(" ");
            const next: Tag = if (i + 1 < @backingInt(x.end)) tags[i + 1] else .eof;
            if (tag == .kw_crate) {
                try r.crateWord(i);
            } else if (next == .colon_colon and
                last != .colon_colon and
                last != .dot and
                last != .dollar and
                r.dependency(i) != null)
            {
                try r.w(r.dependency(i).?);
            } else if (last != .dot and
                r.made.contains(.{ .name = r.view.tokens.text.at(i), .context = r.view.tokens.context(i) }))
            {
                try r.local(r.view, @fromBackingInt(i));
            } else {
                try r.word(@as(t.Token, @fromBackingInt(i)));
            }
            last = tag;
        }
    }

    fn dependency(r: *const Render, i: u32) ?S {
        const f = r.flat orelse return null;
        for (f.crate.options.deps) |d| {
            if (mem.eql(u8, d.name, r.view.word(i))) return f.home(d.crate.options.id);
        }
        return null;
    }

    fn crateWord(r: *Render, i: u32) Error!void {
        const f = r.flat orelse return r.w("crate");
        const ctx = @backingInt(r.view.tokens.context(i));
        const of = if (ctx != 0 and ctx <= f.crate.contexts.items.len)
            f.crate.contexts.items[ctx - 1].macro.owner()
        else
            f.crate.options.id;
        try r.w(f.home(of) orelse "::std");
    }

    fn attr(r: *Render, n: I, inner: bool) Error!void {
        const x = r.tree.as(.attr, n);
        const first = r.tree.list(r.tree.as(.path, x.path).segments)[0];
        if (r.flat != null) {
            const s = r.view.word(@backingInt(r.tree.token(first)));
            for (kept) |k| {
                if (mem.eql(u8, k, s)) break;
            } else if (!mem.startsWith(u8, s, "rustc_")) return;
        }
        try r.w(if (inner) "#![" else "#[");
        if (x.is_unsafe == .yes) try r.w("unsafe(");
        try r.node(x.path);
        if (x.args.start != x.args.end) {
            if (r.view.tokens.tags[@backingInt(x.args.start)] == .eq) try r.w(" ");
            try r.range(x.args);
        }
        if (x.is_unsafe == .yes) try r.w(")");
        try r.w("]");
        if (inner) try r.line() else try r.w(" ");
    }

    /// What decides meaning. Lints, documentation and code generation hints go.
    const kept = [_]S{
        "derive",              "repr",           "default",      "non_exhaustive",
        "no_std",              "no_core",        "feature",      "recursion_limit",
        "no_implicit_prelude", "macro_use",      "macro_export", "lang",
        "fundamental",         "target_feature", "may_dangle",   "marker",
        "const_trait",
    };

    fn attrs(r: *Render, owner: I, l: t.List) Error!void {
        if (r.flat) |f| {
            if (f.owners.get(.{ .buffer = r.buffer, .node = owner })) |d| {
                // After cfg_attr. A derive's own output can hold one, in another buffer.
                for (f.crate.attrs(d)) |p| {
                    if (p.buffer == r.buffer) {
                        if (r.tree.tag(p.node) == .attr) try r.attr(p.node, owner == .none);
                    }
                }
                return;
            }
        }
        for (r.tree.list(l)) |n| if (!r.gone(n) and r.tree.tag(n) == .attr) try r.attr(n, owner == .none);
    }

    fn output(r: *Render, call: I, path: I) ?defs.Place {
        const f = r.flat orelse return null;
        const place: defs.Place = .{ .buffer = r.buffer, .node = call };
        const out = f.crate.output(place) orelse return null;
        if (f.crate.proc(place) != null) return out;
        const res = f.crate.path(.{ .buffer = r.buffer, .node = path }) orelse return null;
        if (res.res != .def or f.home(res.res.def.owner()) == null) return null;
        return out;
    }

    const Mark = struct { tree: *const t.Tree, view: tt.View, buffer: ids.Buffer };

    fn enter(r: *Render, b: ids.Buffer) Mark {
        const m: Mark = .{ .tree = r.tree, .view = r.view, .buffer = r.buffer };
        const c = r.flat.?.crate;
        r.tree = c.ast(b);
        r.view = c.view(b);
        r.buffer = b;
        return m;
    }

    fn leave(r: *Render, m: Mark) void {
        r.tree = m.tree;
        r.view = m.view;
        r.buffer = m.buffer;
    }

    fn invocation(r: *Render, path: I, args: t.Range, open: t.Token) Error!void {
        try r.node(path);
        try r.w("!");
        const tag = r.view.tokens.tags[@backingInt(open)];
        try r.w(if (tag == .l_paren) "(" else if (tag == .l_bracket) "[" else " { ");
        try r.range(args);
        try r.w(if (tag == .l_paren) ")" else if (tag == .l_bracket) "]" else " }");
    }

    fn macro(r: *Render, n: I, path: I, args: t.Range, open: t.Token, l: S, e: S) Error!void {
        const out = r.output(n, path) orelse return r.invocation(path, args, open);
        const m = r.enter(out.buffer);
        defer r.leave(m);
        try r.w(l);
        try r.node(out.node);
        try r.w(e);
    }

    fn statements(r: *Render, l: t.List, last_semi: bool) Error!void {
        const all = r.tree.list(l);
        for (all, 0..) |n, i| {
            if (!r.gone(n)) {
                try r.line();
                try r.node(n);
                if (last_semi and i + 1 == all.len and r.tree.tag(n) == .stmt_expr) try r.w(";");
            }
        }
    }

    fn block(r: *Render, n: I) Error!void {
        const x = r.tree.as(.block, n);
        if (x.label != .none) {
            try r.word(x.label);
            try r.w(": ");
        }
        try r.w(switch (x.kind) {
            .plain => "{",
            .unsafe_ => "unsafe {",
            .const_ => "const {",
            .async_ => "async {",
            .async_move => "async move {",
            .gen => "gen {",
            .gen_move => "gen move {",
            .async_gen => "async gen {",
            .async_gen_move => "async gen move {",
            .try_ => "try {",
        });
        if (r.count(x.stmts) != 0) {
            r.depth += 1;
            try r.statements(x.stmts, false);
            r.depth -= 1;
            try r.line();
        }
        try r.w("}");
    }

    fn generics(r: *Render, n: I) Error!void {
        if (n == .none) return;
        const x = r.tree.as(.generics, n);
        if (r.count(x.params) == 0) return;
        try r.w("<");
        try r.list(x.params, ", ");
        try r.w(">");
    }

    fn where(r: *Render, n: I) Error!void {
        if (n == .none) return;
        const x = r.tree.as(.generics, n);
        if (r.count(x.where_) == 0) return;
        try r.w(" where ");
        try r.list(x.where_, ", ");
    }

    fn binder(r: *Render, l: t.List) Error!void {
        if (r.count(l) == 0) return;
        try r.w("for<");
        try r.list(l, ", ");
        try r.w("> ");
    }

    fn vis(r: *Render, n: I) Error!void {
        if (r.gone(n)) return;
        try r.node(n);
        try r.w(" ");
    }

    fn colon(r: *Render, l: t.List) Error!void {
        if (r.count(l) == 0) return;
        try r.w(": ");
        try r.list(l, " + ");
    }

    fn flags(r: *Render, f: anytype, comptime order: []const struct { S, S }) Error!void {
        inline for (order) |x| if (@field(f, x[0])) try r.w(x[1] ++ " ");
    }

    fn pathNode(r: *Render, n: I, expr: bool) Error!void {
        const x = r.tree.as(.path, n);
        const segs = r.tree.list(x.segments);
        if (x.global == .expected) {
            try r.w(".");
            for (segs) |s| try r.word(r.tree.token(s));
            return;
        }
        if (segs.len == 1 and x.qself == .none and try r.madeBinding(n)) return;
        var first: usize = 0;
        if (x.qself != .none) {
            try r.w("<");
            try r.node(x.qself);
            if (x.trait_len != 0) {
                try r.w(" as ");
                try r.segments(segs[0..x.trait_len], x.global == .yes, false);
            }
            try r.w(">::");
            first = x.trait_len;
        }
        try r.segments(segs[first..], x.qself == .none and x.global == .yes, expr);
    }

    fn segments(r: *Render, segs: []const I, global: bool, expr: bool) Error!void {
        for (segs, 0..) |s, i| {
            const tok = r.tree.token(s);
            const k: u32 = @backingInt(tok);
            if (i != 0) try r.w("::") else if (global and r.dependency(k) == null) try r.w("::");
            if (i == 0 and r.view.tokens.tags[k] == .kw_crate) {
                try r.crateWord(k);
            } else if (i == 0 and (segs.len > 1 or global) and r.dependency(k) != null) {
                try r.w(r.dependency(k).?);
            } else try r.word(tok);
            const args = r.tree.as(.segment, s).args;
            if (r.gone(args)) continue;
            if (expr and r.tree.tag(args) == .angle_args) try r.w("::");
            try r.node(args);
        }
    }

    /// The items a module file or a macro call stands for.
    fn module(r: *Render, n: I, b: ids.Buffer) Error!void {
        const m = r.enter(b);
        defer r.leave(m);
        if (r.tree.tag(n) != .root) return r.node(n);
        for (r.tree.list(r.tree.as(.root, n).items)) |i| {
            if (!r.gone(i)) {
                try r.line();
                try r.node(i);
            }
        }
    }

    fn file(r: *Render, n: I) ?ids.Buffer {
        const f = r.flat orelse return null;
        const c = f.crate;
        const d = f.owners.get(.{ .buffer = r.buffer, .node = n }) orelse return null;
        for (c.children(d)) |child| {
            var b = c.row(child).place.buffer;
            while (c.sources()[@backingInt(b)].from == .call) b = c.sources()[@backingInt(b)].from.call.buffer;
            if (b != r.buffer) return b;
        }
        return null;
    }

    pub fn root(r: *Render) Error!void {
        const x = r.tree.as(.root, .none);
        try r.attrs(.none, x.attrs);
        for (r.tree.list(x.items)) |n| {
            if (!r.gone(n)) {
                try r.line();
                try r.node(n);
            }
        }
        try r.w("\n");
    }

    fn header(r: *Render, n: I, x: anytype, keyword: S) Error!void {
        try r.attrs(n, x.attrs);
        try r.vis(x.vis);
        if (@hasField(@TypeOf(x), "impl_vis") and x.impl_vis != .none) return error.UnprintableConstruct;
        if (@hasField(@TypeOf(x), "flags")) {
            try r.flags(
                x.flags,
                &.{
                    .{ "is_default", "default" }, .{ is_const, const_word }, .{ is_unsafe, unsafe_word },
                    .{ "is_safe", "safe" },       .{ "is_auto", "auto" },
                },
            );
        }
        try r.w(keyword);
        try r.name(n, x.name);
        if (@hasField(@TypeOf(x), "generics")) try r.generics(x.generics);
    }

    fn modes(r: *const Render, pos: u32) bool {
        return edition.enabled(.modes, r.view.tokens.editionAt(pos));
    }

    fn function(r: *Render, n: I) Error!void {
        const x = r.tree.as(.item_fn, n);
        if (x.flags.names_hazard) return error.UnprintableConstruct;
        try r.attrs(n, x.attrs);
        try r.vis(x.vis);
        var said = x.flags;
        said.is_gen = said.is_gen and !said.yields;
        try r.flags(
            said,
            &.{
                .{ "is_default", "default" }, .{ "is_final", "final" },   .{ is_const, const_word },
                .{ "is_async", "async" },     .{ "is_gen", "gen" },       .{ is_unsafe, unsafe_word },
                .{ "is_safe", "safe" },       .{ "is_extern", "extern" },
            },
        );
        try r.optWord(x.abi, " ");
        if (x.flags.pure) try r.w("pure ");
        try r.w("fn ");
        try r.name(n, x.name);
        try r.generics(x.generics);
        try r.w("(");
        const hidden = r.tree.hidden(x, r.tree.list(x.params));
        const visible = x.params.len - hidden;
        try r.list(.{ .start = x.params.start, .len = visible }, ", ");
        try r.w(")");
        try r.opt(if (x.flags.yields) " yields " else " -> ", x.ret);
        if (!r.gone(x.ret) and r.count(x.from) != 0) {
            try r.w(" from ");
            try r.list(x.from, ", ");
        }
        try r.where(x.generics);
        const using: t.List = .{ .start = x.params.start + visible, .len = hidden };
        if (r.count(using) != 0) {
            try r.w(" using ");
            try r.list(using, ", ");
        }
        if (x.effects.start != x.effects.end) {
            try r.w(" ");
            try r.range(x.effects);
        }
        if (r.gone(x.body)) try r.w(";") else {
            try r.w(" ");
            try r.node(x.body);
        }
    }

    fn wrapped(r: *Render, before: S, n: I, after: S) Error!void {
        try r.w(before);
        try r.node(n);
        try r.w(after);
    }

    pub fn node(renderer: *Render, node_id: I) Error!void {
        switch (renderer.edit(node_id)) {
            .keep => {},
            .drop => return,
            .text => |spelling| return renderer.w(spelling),
            .child => |c| return renderer.node(c),
        }
        const syntax_tree = renderer.tree;
        switch (syntax_tree.get(node_id)) {
            .invalid => return error.InvalidTree,
            .lazy_body => |x| try renderer.range(x.body),
            .root => |x| for (syntax_tree.list(x.items)) |item| if (!renderer.gone(item)) {
                try renderer.line();
                try renderer.node(item);
            },
            .attr => try renderer.attr(node_id, false),
            .doc, .clause, .condition => {},
            // It prints for rustc.
            .ty_fails,
            .ty_maybe,
            .expr_fail,
            .expr_before,
            .expr_within,
            .expr_handle,
            => return error.UnprintableConstruct,
            .visibility => |x| switch (x.kind) {
                .public => try renderer.w("pub"),
                .crate => try renderer.w("pub(crate)"),
                .self => try renderer.w("pub(self)"),
                .super => try renderer.w("pub(super)"),
                .in_path => try renderer.wrapped("pub(in ", x.path, ")"),
            },
            .item_use => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.vis(x.vis);
                try renderer.wrapped("use ", x.tree, ";");
            },
            .item_mod => |x| {
                try renderer.header(node_id, x, "mod ");
                try renderer.w(" {");
                renderer.depth += 1;
                if (x.inline_ == .inline_) {
                    for (syntax_tree.list(x.items)) |item| {
                        if (!renderer.gone(item)) {
                            try renderer.line();
                            try renderer.node(item);
                        }
                    }
                } else if (renderer.file(node_id)) |b| {
                    try renderer.module(.none, b);
                } else if (renderer.flat == null) {
                    return error.UnprintableConstruct;
                }
                renderer.depth -= 1;
                try renderer.line();
                try renderer.w("}");
            },
            .item_extern_crate => |x| {
                if (renderer.dependency(@backingInt(x.name))) |p| {
                    // At the file's root the module already has this name.
                    const f = renderer.flat.?;
                    const at_root = f.crate.options.id == f.root and
                        x.rename == .none and
                        f.crate.row(f.owners.get(.{ .buffer = renderer.buffer, .node = node_id }) orelse
                            return error.InvalidTree).parent.index == 0;
                    if (at_root) return;
                    try renderer.vis(x.vis);
                    try renderer.w("use ");
                    try renderer.w(p);
                } else {
                    try renderer.attrs(node_id, x.attrs);
                    try renderer.vis(x.vis);
                    try renderer.w("extern crate ");
                    try renderer.word(x.name);
                }
                if (x.rename != .none) {
                    try renderer.w(" as ");
                    try renderer.word(x.rename);
                }
                try renderer.w(";");
            },
            .item_foreign_mod => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.flags(x.flags, &.{.{ is_unsafe, unsafe_word }});
                try renderer.w("extern ");
                try renderer.optWord(x.abi, " ");
                try renderer.w("{");
                try renderer.lines(x.items, "");
                try renderer.w("}");
            },
            .item_fn => try renderer.function(node_id),
            inline .item_struct, .item_union => |x, tag| {
                try renderer.header(node_id, x, if (tag == .item_struct) "struct " else "union ");
                const record = syntax_tree.tag(x.data) == .data_record;
                if (record) try renderer.where(x.generics);
                try renderer.node(x.data);
                if (!record) {
                    try renderer.where(x.generics);
                    try renderer.w(";");
                }
            },
            .item_enum => |x| {
                try renderer.header(node_id, x, "enum ");
                try renderer.where(x.generics);
                try renderer.w(" {");
                try renderer.lines(x.variants, ",");
                try renderer.w("}");
            },
            .item_trait => |x| {
                try renderer.header(node_id, x, "trait ");
                try renderer.colon(x.bounds);
                try renderer.where(x.generics);
                try renderer.w(" {");
                try renderer.lines(x.items, "");
                try renderer.w("}");
            },
            .item_trait_alias => |x| {
                try renderer.header(node_id, x, "trait ");
                try renderer.w(" = ");
                try renderer.list(x.bounds, " + ");
                try renderer.where(x.generics);
                try renderer.w(";");
            },
            .item_impl => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.vis(x.vis);
                try renderer.flags(x.flags, &.{ .{ "is_default", "default" }, .{ is_unsafe, unsafe_word } });
                try renderer.w("impl");
                try renderer.generics(x.generics);
                try renderer.w(" ");
                try renderer.flags(x.flags, &.{.{ is_const, const_word }});
                if (x.flags.is_negative) try renderer.w("!");
                if (!renderer.gone(x.trait)) {
                    try renderer.pathNode(x.trait, false);
                    try renderer.w(" for ");
                }
                try renderer.node(x.self);
                try renderer.where(x.generics);
                try renderer.w(" {");
                try renderer.lines(x.items, "");
                try renderer.w("}");
            },
            .item_type => |x| {
                try renderer.header(node_id, x, "type ");
                try renderer.colon(x.bounds);
                try renderer.opt(" = ", x.ty);
                try renderer.where(x.generics);
                try renderer.w(";");
            },
            inline .item_const, .item_static => |x, tag| {
                try renderer.header(
                    node_id,
                    x,
                    if (tag == .item_const) "const " else if (x.flags.is_mut) "static mut " else "static ",
                );
                try renderer.opt(": ", x.ty);
                try renderer.opt(" = ", x.value);
                try renderer.w(";");
            },
            .item_macro_rules => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.w("macro_rules! ");
                try renderer.name(node_id, x.name);
                try renderer.w(" { ");
                try renderer.range(x.body);
                try renderer.w(" }");
            },
            .item_macro => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.vis(x.vis);
                try renderer.w("macro ");
                try renderer.name(node_id, x.name);
                try renderer.w(" ");
                try renderer.range(x.body);
            },
            .item_macro_call => |x| {
                if (renderer.output(node_id, x.path)) |out| return renderer.module(out.node, out.buffer);
                try renderer.attrs(node_id, x.attrs);
                try renderer.invocation(x.path, x.args, x.open);
                if (renderer.view.tokens.tags[@backingInt(x.open)] != .l_brace) try renderer.w(";");
            },
            .item_reuse => return error.UnprintableConstruct,
            .item_global_asm => |x| {
                try renderer.w("global_asm!(");
                try renderer.range(x.args);
                try renderer.w(");");
            },
            .use_tree => |x| {
                const whole = x.kind == .simple and x.prefix != .none;
                if (whole) {
                    const segs = syntax_tree.list(syntax_tree.as(.path, x.prefix).segments);
                    if (segs.len == 1) {
                        if (renderer.dependency(@backingInt(syntax_tree.token(segs[0])))) |p| {
                            try renderer.w(p);
                            if (x.rename != .none) {
                                try renderer.w(" as ");
                                try renderer.word(x.rename);
                            }
                            return;
                        }
                    }
                }
                if (x.prefix != .none) {
                    if (syntax_tree.as(.path, x.prefix).segments.len == 0) {
                        if (syntax_tree.as(.path, x.prefix).global == .yes) try renderer.w("::");
                    } else {
                        const p = syntax_tree.as(.path, x.prefix);
                        // The separator that follows a one-name prefix makes it a crate path.
                        const segs = syntax_tree.list(p.segments);
                        if (segs.len == 1 and
                            x.kind != .simple and
                            renderer.dependency(@backingInt(syntax_tree.token(segs[0]))) != null)
                            try renderer.w(renderer.dependency(@backingInt(syntax_tree.token(segs[0]))).?)
                        else
                            try renderer.node(x.prefix);
                        if (x.kind != .simple) try renderer.w("::");
                    }
                }
                switch (x.kind) {
                    .simple => {},
                    .glob => try renderer.w("*"),
                    .nested => {
                        try renderer.w("{");
                        try renderer.list(x.children, ", ");
                        try renderer.w("}");
                    },
                }
                if (x.rename != .none) {
                    try renderer.w(" as ");
                    try renderer.word(x.rename);
                }
            },
            .generics => return error.InvalidTree,
            .param_lifetime => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.word(x.name);
                try renderer.colon(x.bounds);
            },
            .param_type => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.word(x.name);
                try renderer.colon(x.bounds);
                try renderer.opt(" = ", x.default);
            },
            .param_const => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.w("const ");
                try renderer.word(x.name);
                try renderer.wrapped(": ", x.ty, "");
                try renderer.opt(" = ", x.default);
            },
            .where_bound => |x| {
                try renderer.binder(x.binder);
                try renderer.wrapped("", x.ty, ": ");
                try renderer.list(x.bounds, " + ");
            },
            .where_const => |x| try renderer.wrapped("const ", x.value, ""),
            .where_outlives => |x| {
                try renderer.word(x.lifetime);
                try renderer.w(": ");
                try renderer.list(x.bounds, " + ");
            },
            .bound_trait => |x| {
                try renderer.binder(x.binder);
                try renderer.flags(x.flags, &.{ .{ is_const, const_word }, .{ "maybe_const", "[const]" } });
                if (x.flags.maybe) try renderer.w("?");
                if (x.flags.negative) try renderer.w("!");
                try renderer.flags(x.flags, &.{.{ "is_async", "async" }});
                try renderer.pathNode(x.path, false);
            },
            .bound_outlives => |x| try renderer.word(x.lifetime),
            .bound_use => |x| {
                try renderer.w("use<");
                try renderer.list(x.args, ", ");
                try renderer.w(">");
            },
            .lifetime => try renderer.word(syntax_tree.token(node_id)),
            .data_unit => {},
            .data_tuple => |x| {
                try renderer.w("(");
                try renderer.list(x.fields, ", ");
                try renderer.w(")");
            },
            .data_record => |x| {
                try renderer.w(" {");
                if (renderer.count(x.fields) != 0) try renderer.lines(x.fields, ",");
                try renderer.w("}");
            },
            .field => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.vis(x.vis);
                try renderer.flags(x.flags, &.{.{ is_unsafe, unsafe_word }});
                try renderer.optWord(x.name, ": ");
                try renderer.node(x.ty);
                try renderer.opt(" = ", x.default);
            },
            .variant => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.word(x.name);
                try renderer.node(x.data);
                try renderer.opt(" = ", x.discriminant);
            },
            .param => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.w(switch (x.mode) {
                    .rust, .look => "",
                    .change => mut_word,
                    .keep => "move ",
                });
                try renderer.opt("", x.pat);
                if (x.ty == .none) {
                    // Closures leave the type out; so does `...`.
                    if (renderer.view.tokens.tags[@backingInt(syntax_tree.token(node_id))] == .dot_dot_dot) {
                        try renderer.w("...");
                    } else if (x.pat != .none and variadic(renderer, x.pat)) {
                        try renderer.w(": ...");
                    }
                } else try renderer.wrapped(if (renderer.gone(x.pat)) "" else ": ", x.ty, "");
            },
            .param_self => |x| {
                try renderer.attrs(node_id, x.attrs);
                // Foreign receivers still spell the borrow, even in 2027.
                const pos = @backingInt(syntax_tree.token(node_id));
                const first = renderer.view.tokens.tags[pos];
                if (renderer.modes(pos) and first == .kw_move) try renderer.w("move ");
                if (x.by_ref == .yes and (first == .amp or !renderer.modes(pos))) {
                    try renderer.w("&");
                    try renderer.optWord(x.lifetime, " ");
                }
                if (x.mutability == .mut) try renderer.w(mut_word);
                try renderer.w("self");
                if (syntax_tree.tag(x.ty) != .ty_self_implicit) try renderer.wrapped(": ", x.ty, "");
            },
            .path => try renderer.pathNode(node_id, true),
            .segment => return error.InvalidTree,
            .angle_args => |x| {
                try renderer.w("<");
                try renderer.list(x.args, ", ");
                try renderer.opt("; ", x.length);
                try renderer.w(">");
            },
            .paren_args => |x| {
                try renderer.w("(");
                try renderer.list(x.inputs, ", ");
                try renderer.w(")");
                try renderer.opt(" -> ", x.output);
            },
            .rtn_args => try renderer.w("(..)"),
            .arg_const => |x| try renderer.node(x.value),
            .assoc_eq => |x| {
                try renderer.word(x.name);
                try renderer.opt("", x.args);
                try renderer.wrapped(" = ", x.value, "");
            },
            .assoc_bound => |x| {
                try renderer.word(x.name);
                try renderer.opt("", x.args);
                try renderer.w(": ");
                try renderer.list(x.bounds, " + ");
            },

            .ty_path => |x| try renderer.pathNode(x.path, false),
            .ty_ref => |x| {
                try renderer.w("&");
                try renderer.optWord(x.lifetime, " ");
                if (x.mutability == .mut) try renderer.w(mut_word);
                try renderer.node(x.ty);
            },
            .ty_ptr => |x| try renderer.wrapped(if (x.mutability == .mut) "*mut " else "*const ", x.ty, ""),
            .ty_slice => |x| try renderer.wrapped("[", x.elem, "]"),
            .ty_array => |x| {
                try renderer.wrapped("[", x.elem, "; ");
                try renderer.wrapped("", x.len, "]");
            },
            .ty_tuple => |x| try renderer.tuple(x.elems),
            .ty_union => |x| try renderer.list(x.elems, " | "),
            .ty_paren => |x| try renderer.wrapped("(", x.ty, ")"),
            .ty_never => try renderer.w("!"),
            .ty_infer => try renderer.w("_"),
            .ty_impl => |x| {
                try renderer.w("impl ");
                try renderer.list(x.bounds, " + ");
            },
            .ty_dyn => |x| {
                if (x.bare == .no) try renderer.w("dyn ");
                try renderer.list(x.bounds, " + ");
            },
            .ty_fn => |x| {
                try renderer.binder(x.binder);
                try renderer.flags(x.flags, &.{ .{ is_unsafe, unsafe_word }, .{ "is_extern", "extern" } });
                try renderer.optWord(x.abi, " ");
                if (x.flags.pure) try renderer.w("pure ");
                try renderer.w("fn(");
                try renderer.list(x.params, ", ");
                try renderer.w(")");
                try renderer.opt(" -> ", x.ret);
            },
            .ty_macro => |x| try renderer.macro(node_id, x.path, x.args, x.open, "", ""),
            .ty_record, .ty_const, .ty_typeof, .ty_unsafe_binder => return error.UnprintableConstruct,
            .ty_pattern => |x| {
                try renderer.node(x.ty);
                if (x.pat == .none) try renderer.w(" is !null") else try renderer.wrapped(" is ", x.pat, "");
            },
            .ty_self_implicit => {},

            .pat_wild => try renderer.w("_"),
            .pat_rest => try renderer.w(".."),
            .pat_never => try renderer.w("!"),
            .pat_bind => |x| {
                if (x.flags.is_mut) try renderer.w(mut_word);
                if (x.flags.by_ref) try renderer.w("ref ");
                if (x.flags.ref_mut) try renderer.w(mut_word);
                try renderer.binding(node_id, x.name);
                try renderer.opt(" @ ", x.sub);
            },
            .pat_path => |x| try renderer.node(x.path),
            .pat_lit => |x| try renderer.node(x.value),
            .pat_range => |x| {
                try renderer.opt("", x.start);
                try renderer.w(if (x.kind == .closed) "..=" else "..");
                try renderer.opt("", x.end);
            },
            .pat_ref => |x| try renderer.wrapped(if (x.mutability == .mut) "&mut " else "&", x.pat, ""),
            .pat_deref => |x| try renderer.wrapped("builtin # deref(", x.pat, ")"),
            .pat_box => |x| try renderer.wrapped("box ", x.pat, ""),
            .pat_tuple => |x| {
                // `(..)` and `(a, ..)` have no last comma to keep.
                const all = syntax_tree.list(x.elems);
                if (renderer.count(x.elems) == 1 and all.len == 1 and syntax_tree.tag(all[0]) == .pat_rest) {
                    try renderer.w("(..)");
                } else {
                    try renderer.tuple(x.elems);
                }
            },
            .pat_slice => |x| {
                try renderer.w("[");
                try renderer.list(x.elems, ", ");
                try renderer.w("]");
            },
            .pat_tuple_struct => |x| {
                try renderer.wrapped("", x.path, "(");
                try renderer.list(x.elems, ", ");
                try renderer.w(")");
            },
            .pat_struct => |x| {
                try renderer.wrapped("", x.path, " { ");
                try renderer.list(x.fields, ", ");
                if (x.rest == .yes) try renderer.w(if (renderer.count(x.fields) != 0) ", .." else "..");
                try renderer.w(" }");
            },
            .pat_field => |x| {
                try renderer.attrs(node_id, x.attrs);
                if (x.shorthand == .no or renderer.madeName(x.name)) {
                    try renderer.word(x.name);
                    try renderer.w(": ");
                }
                try renderer.node(x.pat);
            },
            .pat_or => |x| try renderer.list(x.alts, " | "),
            .pat_paren => |x| try renderer.wrapped("(", x.pat, ")"),
            .pat_guard => |x| {
                try renderer.node(x.pat);
                try renderer.wrapped(" if ", x.cond, "");
            },
            .pat_macro => |x| try renderer.macro(node_id, x.path, x.args, x.open, "", ""),

            .stmt_let => |x| {
                try renderer.attrs(node_id, x.attrs);
                if (x.is_super == .yes) try renderer.w("super ");
                try renderer.wrapped("let ", x.pat, "");
                try renderer.opt(": ", x.ty);
                try renderer.opt(" = ", x.init);
                try renderer.opt(" else ", x.else_);
                try renderer.w(";");
            },
            .stmt_expr => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.node(x.value);
                if (x.semi == .yes) try renderer.w(";");
            },
            .stmt_macro => |x| {
                if (renderer.output(node_id, x.path)) |out| {
                    const m = renderer.enter(out.buffer);
                    defer renderer.leave(m);
                    if (renderer.tree.tag(out.node) == .block) {
                        return renderer.statements(renderer.tree.as(.block, out.node).stmts, x.semi == .yes);
                    }
                    try renderer.node(out.node);
                    if (x.semi == .yes) try renderer.w(";");
                    return;
                }
                try renderer.invocation(x.path, x.args, x.open);
                if (x.semi == .yes) try renderer.w(";");
            },
            .stmt_empty => try renderer.w(";"),

            .block => try renderer.block(node_id),
            .lit => try renderer.word(syntax_tree.token(node_id)),
            .expr_path => |x| try renderer.node(x.path),
            .expr_unary => |x| try renderer.wrapped(switch (x.op) {
                .neg => "-",
                .not => "!",
                .deref => "*",
            }, x.value, ""),
            inline .expr_binary, .expr_assign_op => |x| {
                try renderer.node(x.lhs);
                try renderer.w(" ");
                try renderer.w(renderer.view.word(@backingInt(x.op_token)));
                try renderer.w(" ");
                try renderer.node(x.rhs);
            },
            .expr_assign => |x| {
                try renderer.node(x.lhs);
                try renderer.wrapped(" = ", x.rhs, "");
            },
            .expr_borrow => |x| try renderer.wrapped(switch (x.raw) {
                .not => if (x.mutability == .mut) "&mut " else "&",
                .raw_const => "&raw const ",
                .raw_mut => "&raw mut ",
            }, x.value, ""),
            .expr_mode => |x| try renderer.wrapped(switch (x.mode) {
                .change => mut_word,
                .keep => "move ",
                .rust, .look => return error.InvalidTree,
            }, x.value, ""),
            // The parser retains the parentheses that override precedence
            // (including a left-nested `??`) as expr_paren nodes.
            .expr_is => |x| {
                try renderer.node(x.value);
                try renderer.opt(" is ", x.pat);
            },
            .expr_default => |x| {
                try renderer.node(x.value);
                try renderer.opt(" ?? ", x.other);
            },
            .expr_text => {
                try renderer.w("f");
                try renderer.word(syntax_tree.token(node_id));
            },
            .from_source => |x| {
                try renderer.word(x.name);
                if (x.field.unwrap()) |field| {
                    try renderer.w(".");
                    try renderer.word(field);
                }
            },
            .expr_cast => |x| {
                try renderer.node(x.value);
                try renderer.wrapped(" as ", x.ty, "");
            },
            .expr_range => |x| {
                try renderer.opt("", x.start);
                try renderer.w(if (x.kind == .closed) "..=" else "..");
                try renderer.opt("", x.end);
            },
            .expr_call => |x| {
                try renderer.wrapped("", x.callee, "(");
                try renderer.list(x.args, ", ");
                try renderer.w(")");
            },
            .expr_method => |x| {
                try renderer.wrapped("", x.receiver, ".");
                try renderer.word(x.name);
                try renderer.opt("::", x.generics);
                try renderer.w("(");
                try renderer.list(x.args, ", ");
                try renderer.w(")");
            },
            .expr_field => |x| {
                try renderer.wrapped("", x.value, ".");
                const spelling = renderer.view.word(@backingInt(x.name));
                const dot = mem.indexOfScalar(u8, spelling, '.') orelse spelling.len;
                switch (x.part) {
                    .whole => try renderer.word(x.name),
                    .first => try renderer.w(spelling[0..dot]),
                    .second => try renderer.w(spelling[@min(spelling.len, dot + 1)..]),
                }
            },
            .expr_index => |x| {
                try renderer.wrapped("", x.value, "[");
                try renderer.wrapped("", x.index, "]");
            },
            .expr_member => return error.UnprintableConstruct,
            .expr_try => |x| {
                try renderer.node(x.value);
                if (syntax_tree.tag(x.value) == .expr_try and renderer.modes(@backingInt(syntax_tree.token(node_id)))) {
                    try renderer.w(" ");
                }
                try renderer.w("?");
            },
            .expr_await => |x| try renderer.wrapped("", x.value, ".await"),
            .expr_if => |x| {
                try renderer.wrapped("if ", x.cond, " ");
                try renderer.node(x.then);
                try renderer.opt(" else ", x.else_);
            },
            .expr_let => |x| {
                try renderer.wrapped("let ", x.pat, " = ");
                try renderer.node(x.value);
            },
            .expr_match => |x| {
                try renderer.wrapped("match ", x.value, " {");
                try renderer.lines(x.arms, ",");
                try renderer.w("}");
            },
            .arm => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.node(x.pat);
                try renderer.opt(" if ", x.guard);
                try renderer.wrapped(" => ", x.body, "");
            },
            .expr_with => return error.UnprintableConstruct,
            .expr_while => |x| {
                try renderer.optWord(x.label, ": ");
                try renderer.wrapped("while ", x.cond, " ");
                try renderer.node(x.body);
            },
            .expr_for => |x| {
                if (x.kind == .@"inline") return error.UnprintableConstruct;
                try renderer.optWord(x.label, ": ");
                try renderer.wrapped(if (x.kind == .await) "for await " else "for ", x.pat, " in ");
                try renderer.wrapped("", x.iter, " ");
                try renderer.node(x.body);
            },
            .expr_loop => |x| {
                try renderer.optWord(x.label, ": ");
                try renderer.wrapped("loop ", x.body, "");
            },
            .expr_break => |x| {
                try renderer.w("break");
                if (x.label != .none) {
                    try renderer.w(" ");
                    try renderer.word(x.label);
                }
                try renderer.opt(" ", x.value);
            },
            .expr_continue => |x| {
                try renderer.w("continue");
                if (x.label != .none) {
                    try renderer.w(" ");
                    try renderer.word(x.label);
                }
            },
            .expr_return => |x| {
                try renderer.w("return");
                try renderer.opt(" ", x.value);
            },
            .expr_yield => |x| {
                try renderer.w("yield");
                try renderer.opt(" ", x.value);
            },
            .expr_become => |x| try renderer.wrapped("become ", x.value, ""),
            .expr_yeet => |x| {
                try renderer.w("do yeet");
                try renderer.opt(" ", x.value);
            },
            .expr_closure => |x| if (x.flags.row) try renderer.node(x.body) else {
                try renderer.binder(x.binder);
                try renderer.flags(
                    x.flags,
                    &.{
                        .{ is_const, const_word }, .{ "is_static", "static" }, .{ "is_async", "async" },
                        .{ "is_gen", "gen" },      .{ "is_move", "move" },
                    },
                );
                try renderer.w("|");
                try renderer.list(x.params, ", ");
                try renderer.w("|");
                try renderer.opt(" -> ", x.ret);
                try renderer.wrapped(" ", x.body, "");
            },
            .expr_tuple => |x| try renderer.tuple(x.elems),
            .expr_array => |x| {
                try renderer.w("[");
                try renderer.list(x.elems, ", ");
                try renderer.w("]");
            },
            .expr_repeat => |x| {
                try renderer.wrapped("[", x.value, "; ");
                try renderer.wrapped("", x.len, "]");
            },
            .expr_struct => |x| {
                try renderer.wrapped("", x.path, " { ");
                try renderer.list(x.fields, ", ");
                const comma: S = if (renderer.count(x.fields) != 0) ", " else "";
                if (x.rest == .yes or !renderer.gone(x.base)) try renderer.w(comma);
                if (x.rest == .yes) try renderer.w("..");
                try renderer.opt("..", x.base);
                try renderer.w(" }");
            },
            .expr_struct_field => |x| {
                try renderer.attrs(node_id, x.attrs);
                // An edited value needs the name it stood for.
                if (x.shorthand == .no or renderer.edit(x.value) != .keep or renderer.madeName(x.name)) {
                    try renderer.word(x.name);
                    try renderer.w(": ");
                }
                try renderer.node(x.value);
            },
            .expr_paren => |x| try renderer.wrapped("(", x.value, ")"),
            .expr_infer => try renderer.w("_"),
            .expr_row => {},
            .expr_builtin => |x| {
                try renderer.w("builtin # ");
                try renderer.word(x.name);
                try renderer.w("(");
                try renderer.range(x.args);
                try renderer.w(")");
            },
            // An expansion is one expression whatever stands around it.
            .expr_macro => |x| try renderer.macro(node_id, x.path, x.args, x.open, "(", ")"),
            .expr_attrs => |x| {
                try renderer.attrs(node_id, x.attrs);
                try renderer.node(x.value);
            },
        }
    }

    fn variadic(r: *const Render, pat: I) bool {
        const tags = r.view.tokens.tags;
        var i: u32 = @backingInt(r.tree.token(pat));
        while (i < tags.len and tags[i] != .comma and tags[i] != .r_paren and tags[i] != .pipe) : (i += 1) {
            if (tags[i] == .dot_dot_dot) return true;
        }
        return false;
    }
};

test "reduce.printed source parses back to the same tree" {
    try roundTrip(.blaze, .both, &.{"unsafe impl<T: ?Sized> Flat for T where const { is_flat::<T>() } {}"});
    try roundTrip(.rust2024, .outline, &.{
        "#![no_std] use a::{self, b as _, c::*}; pub(in a::b) mod m { extern \"C\" { fn f(x: u8, ...); static mut S: u8; } } extern crate alloc as x;",
        "struct U; pub struct T<'a: 'b, X: ?Sized + 'a = u8, const N: usize = 3>(pub &'a X, [u8; N]) where X: Fn(u8) -> u8; #[repr(u8)] enum E { A = 1, B(u8), C { x: u8 } } union V { a: u8 }",
        "unsafe impl<T> !Send for S<T> where for<'a> &'a T: Tr<Item = u8, G<'a>: Copy> {} auto trait Q {} trait R: S { type A<'x>: B where Self: 'x; const C: u8 = 1; fn f(&'a mut self, _: impl Fn()) -> Self::A<'_>; }",
        "async fn f(mut self: Box<Self>) -> impl Tr + use<'a, T> { let (a, ref mut b @ [_, .., 1..=2], &mut C { x, y: Some(z), .. }): (u8,) = <T as A>::b::<u8> else { return }; 'l: loop { break 'l } }",
        "fn g() { x.0.1 += -1 * !y as u8 << 2; if let Some(x) = a && b { S { x, y: 1, ..z } } else if c {} else { [0; 3] }; for i in 0.. { match i { 1 | 2 if q => {} _ => a?.b::<T>(1)[2].await } } |x: u8, (y, _)| -> u8 { x } }",
        "macro_rules! m { ($($x:expr),* $(,)?) => { $crate::f($($x),*) } } fn h() { m!(1, a >= b); let r#fn = &raw const p; unsafe { const { 1 } } ; (move || (1,), .., ..=2) }",
    });
}

test "reduce.modes print full and lazy bodies with the same operators and parameters" {
    try roundTrip(.blaze2027, .both, &.{
        "trait R { fn get(self); fn set(mut self); fn take(move self); fn edit(move mut self); fn typed(self: T); }",
        "fn choose<T>(#[a] mut a: T, b: T, move c: T, move mut d: T) -> &T from a, b.c where T: Tr using mut cap: &mut Log / {io} {}",
        "fn squares(xs: [f32; n], ys: [f32; n]) -> Vec<f32; n> {}",
        "extern \"C\" fn read(&mut self, mut x: T); extern { fn take(self, mut x: T); }",
        "fn live(a: List<T>) yields &T from a where T: X { yield a; }",
        "fn call() { f(move a + b, mut c[i], move || x); data.where(mut a, .size > 10k, move b); }",
        "fn head() { let x = move a; match mut x { _ => y, }; for i in move b {} while let Some(n) = mut v {} if let Some(z) = move c {} }",
        "fn op() { if x is Some(n) && n > 3 {} (a ?? b) ?? c || d ?? e; (x is (A | B)) == y; x? ?; (y?)?; f\"{n}\" }",
    });
    for ([_]ids.Edition{ .rust2024, .blaze }) |ed| try roundTrip(ed, .both, &.{
        "trait R { fn f(&mut self, mut x: T); fn g(mut self); } fn h() { let is = from; x?? }",
    });
}

fn roundTrip(ed: ids.Edition, check: enum { outline, both }, sources: []const S) !void {
    const T = std.testing;
    const parse = @import("../rust/syntax/parse.zig");
    var arena = std.heap.ArenaAllocator.init(T.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(@import("../rust/symbols.zig").Symbols);
    try syms.init(a);
    defer syms.deinit();
    for (sources) |src| {
        errdefer std.debug.print("{s}\n", .{src});
        const first = try tt.lex(a, syms, src, ed);
        const one = try parse.parse(a, &first.tokens, .file, 0);
        try T.expectEqual(0, one.tree.faults().len);
        var r: Render = .init(a, &one.tree, first);
        try r.root();
        const again = try tt.lex(a, syms, r.out.items, ed);
        const two = try parse.parse(a, &again.tokens, .file, 0);
        errdefer std.debug.print("{s}\n", .{r.out.items});
        try T.expectEqual(0, two.tree.faults().len);
        try T.expectEqualSlices(t.Tag, one.tree.grown.?.rows.items(.tag), two.tree.grown.?.rows.items(.tag));
        if (check == .outline) continue;

        const full = try parse.parseFull(a, &first.tokens);
        try T.expectEqual(0, full.tree.faults().len);
        var body: Render = .init(a, &full.tree, first);
        try body.root();
        errdefer std.debug.print("{s}\n", .{body.out.items});
        for ([_]tt.View{ again, try tt.lex(a, syms, body.out.items, ed) }) |printed| {
            const back = try parse.parseFull(a, &printed.tokens);
            try T.expectEqual(0, back.tree.faults().len);
            try T.expectEqualSlices(t.Tag, full.tree.grown.?.rows.items(.tag), back.tree.grown.?.rows.items(.tag));
            // A lost mode or field name need not change the tags.
            try T.expectEqualSlices(Tag, first.tokens.tags, printed.tokens.tags);
            for (0..first.tokens.tags.len) |k| try T.expectEqual(first.tokens.text.at(k), printed.tokens.text.at(k));
        }
    }
}

test "reduce.print using, where and effects in one order without losing hidden parameters" {
    const T = std.testing;
    const parse = @import("../rust/syntax/parse.zig");
    var arena = std.heap.ArenaAllocator.init(T.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(@import("../rust/symbols.zig").Symbols);
    try syms.init(a);
    defer syms.deinit();
    const prefix = "pure fn g(x: pure fn(T)) {} ";
    for ([_]S{
        prefix ++ "fn f<T>(x: T) -> T where T: X using alloc: A / {io} {}",
        prefix ++ "fn f<T>(x: T) -> T using alloc: A, where T: X, / {io} {}",
        prefix ++ "fn f<T>(x: T) -> T using alloc: A / {io} where T: X, {}",
    }) |src| {
        const first = try tt.lex(a, syms, src, .blaze);
        const one = try parse.parse(a, &first.tokens, .file, 0);
        try T.expectEqual(0, one.tree.faults().len);
        var r: Render = .init(a, &one.tree, first);
        try r.root();
        try T.expect(mem.indexOf(u8, r.out.items, "pure fn g(x: pure fn(T))") != null);
        try T.expect(mem.indexOf(u8, r.out.items, "fn f<T>(x: T) -> T where T: X using alloc: A / { io }") != null);
        const again = try tt.lex(a, syms, r.out.items, .blaze);
        const two = try parse.parse(a, &again.tokens, .file, 0);
        try T.expectEqual(0, two.tree.faults().len);
    }
}

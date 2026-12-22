//! Isolated function fixture. Empty surrounding module, no imports or
//! prelude. These facts cannot establish that the surrounding crate checks.
const std = @import("std");
const ids = @import("../ids.zig");
const defs = @import("../names/defs.zig");
const query = @import("../items/query.zig");
const ty = @import("../types/ty.zig");
const tree = @import("../syntax/tree.zig");
const Symbols = @import("../symbols.zig").Symbols;
const Origin = @import("hir.zig").Origin;
const I = tree.Index;
const Def = ids.Def;
const Symbol = ids.Symbol;
const A = std.mem.Allocator;
const buffer: ids.Buffer = @fromBackingInt(0);

fn place(node: I) defs.Place {
    return .{ .node = node, .buffer = buffer };
}

const fixture = @import("../items/fixture.zig");
const DB = @import("../items/mod.zig").Database(fixture.Crate);

pub const File = struct {
    crate: *fixture.Crate,
    q: DB.Worker,

    pub fn init(a: A, src: *const defs.Source, symbols: *Symbols, global: *ty.Global) !File {
        const crate = try a.create(fixture.Crate);
        crate.* = try fixture.fromTree(a, symbols, src.tokens, src.tree);
        const db = try a.create(DB);
        db.* = try DB.init(a, symbols, global, &.{crate}, &.{crate.count()}, 1);
        return .{ .crate = crate, .q = db.worker(a, 0) };
    }
};

pub const Facts = struct {
    a: A,
    src: *const defs.Source,
    crate: *const fixture.Crate,
    owner: Def,
    resolutions: std.AutoHashMapUnmanaged(I, defs.Partial) = .empty,

    pub fn init(a: A, file: *File, node: I) !Facts {
        const src = &file.crate.source;
        const owner = file.crate.owners[@backingInt(node)];
        if (owner == Def.none or file.crate.row(owner).place.node != node) return error.IsolatedOwner;
        const t = &src.tree;
        const f = t.as(.item_fn, node);
        if (f.flags.variadic) return error.IsolatedVariadic;
        if (f.flags.is_async or f.flags.is_gen) return error.IsolatedCoroutine;
        var facts: Facts = .{ .a = a, .src = src, .owner = owner, .crate = file.crate };
        var scope: Scope = .{ .facts = &facts };
        for (t.list(f.params)) |param| {
            if (t.tag(param) == .param_self) {
                if (t.as(.param_self, param).attrs.len != 0) return error.IsolatedParameterAttribute;
                const name = @import("../symbols.zig").known("self");
                try scope.active.put(a, name, scope.stack.items.len);
                try scope.stack.append(a, .{ .name = name, .node = param, .prev = null });
                continue;
            }
            const arg = t.as(.param, param);
            if (arg.attrs.len != 0) return error.IsolatedParameterAttribute;
            try scope.pattern(arg.pat, 0, 0);
        }
        try scope.walk(f.body, 0);
        return facts;
    }

    pub fn row(self: *const Facts, d: Def) defs.Row {
        return self.crate.row(d);
    }
    pub fn children(self: *const Facts, d: Def) []const Def {
        return self.crate.children(d);
    }
    pub fn sources(self: *const Facts) []const defs.Source {
        return self.crate.sources();
    }
    pub fn path(self: *const Facts, p: defs.Place) ?defs.Partial {
        return self.resolutions.get(p.node) orelse self.crate.path(p);
    }
    pub fn expansion(_: *const Facts, _: defs.Place) ?ids.Buffer {
        return null;
    }

    fn single(self: *const Facts, node: I) ?Symbol {
        const t = &self.src.tree;
        const p = t.as(.path, node);
        if (p.global == .yes or p.qself != .none or p.segments.len != 1) return null;
        const seg = t.list(p.segments)[0];
        if (t.as(.segment, seg).args != .none) return null;
        return self.src.tokens.text[@backingInt(t.token(seg))];
    }
};

const Scope = struct {
    facts: *Facts,
    active: std.AutoHashMapUnmanaged(Symbol, usize) = .empty,
    stack: std.ArrayList(Binding) = .empty,

    const Binding = struct { name: Symbol, node: I, prev: ?usize };

    fn restore(self: *Scope, mark: usize) void {
        while (self.stack.items.len > mark) {
            const last = self.stack.pop().?;
            if (last.prev) |i| {
                self.active.getPtr(last.name).?.* = i;
            } else {
                _ = self.active.remove(last.name);
            }
        }
    }

    fn pattern(self: *Scope, node: I, mark: usize, depth: usize) anyerror!void {
        if (depth >= 128) return error.IsolatedDepth;
        const f = self.facts;
        const t = &f.src.tree;
        switch (t.get(node)) {
            .pat_bind => |p| {
                const name = f.src.tokens.text[@backingInt(p.name)];
                const slot = try self.active.getOrPut(f.a, name);
                const prev = if (slot.found_existing) slot.value_ptr.* else null;
                if (prev != null and prev.? >= mark) return error.IsolatedDuplicateBinding;
                slot.value_ptr.* = self.stack.items.len;
                try self.stack.append(f.a, .{ .name = name, .node = node, .prev = prev });
                try f.resolutions.put(f.a, node, .{ .res = .{ .local = place(node) } });
                if (p.sub != .none) try self.pattern(p.sub, mark, depth + 1);
            },
            inline .pat_tuple, .pat_slice => |p| for (t.list(p.elems)) |elem| try self.pattern(elem, mark, depth + 1),
            inline .pat_ref, .pat_paren => |p| try self.pattern(p.pat, mark, depth + 1),
            .pat_or => |p| {
                const before = self.stack.items.len;
                for (t.list(p.alts)) |alt| {
                    try self.pattern(alt, mark, depth + 1);
                    if (before != self.stack.items.len) return error.IsolatedOrBinding;
                }
            },
            .pat_lit => |p| try self.walk(p.value, depth + 1),
            .pat_range => |p| {
                try self.walk(p.start, depth + 1);
                try self.walk(p.end, depth + 1);
            },
            .pat_wild, .pat_rest, .pat_never => {},
            else => return error.IsolatedPattern,
        }
    }

    fn walk(self: *Scope, node: I, depth: usize) anyerror!void {
        if (node == .none) return;
        if (depth >= 128) return error.IsolatedDepth;
        const f = self.facts;
        const t = &f.src.tree;
        const next = depth + 1;
        const mark = self.stack.items.len;
        switch (t.get(node)) {
            .expr_path => |p| {
                const name = f.single(p.path) orelse return error.IsolatedValuePath;
                const res: defs.Res = if (self.active.get(name)) |i|
                    .{ .local = place(self.stack.items[i].node) }
                else if (f.crate.path(place(p.path))) |resolved| resolved.res else return error.IsolatedValuePath;
                try f.resolutions.put(f.a, p.path, .{ .res = res });
            },
            .block => |b| {
                defer self.restore(mark);
                for (t.list(b.stmts)) |s| try self.walk(s, next);
            },
            .stmt_let => |s| {
                if (s.attrs.len != 0) return error.IsolatedStatementAttribute;
                try self.walk(s.init, next);
                try self.walk(s.else_, next);
                try self.pattern(s.pat, mark, next);
            },
            .stmt_expr => |s| {
                if (s.attrs.len != 0) return error.IsolatedStatementAttribute;
                try self.walk(s.value, next);
            },
            .expr_if => |e| {
                try self.walk(e.cond, next);
                try self.walk(e.then, next);
                self.restore(mark);
                try self.walk(e.else_, next);
            },
            .expr_let => |e| {
                try self.walk(e.value, next);
                try self.pattern(e.pat, mark, next);
            },
            .expr_while => |e| {
                defer self.restore(mark);
                try self.walk(e.cond, next);
                try self.walk(e.body, next);
            },
            .expr_loop => |e| try self.walk(e.body, next),
            .expr_match => |e| {
                try self.walk(e.value, next);
                for (t.list(e.arms)) |arm| {
                    defer self.restore(mark);
                    const m = t.as(.arm, arm);
                    if (m.attrs.len != 0) return error.IsolatedArmAttribute;
                    try self.pattern(m.pat, mark, next);
                    try self.walk(m.guard, next);
                    try self.walk(m.body, next);
                }
            },
            inline .expr_assign, .expr_assign_op, .expr_binary => |e| {
                try self.walk(e.lhs, next);
                try self.walk(e.rhs, next);
            },
            inline .expr_borrow, .expr_unary, .expr_paren, .expr_cast, .expr_return, .expr_break, .expr_field, .expr_try, .expr_await => |e| try self.walk(e.value, next),
            .expr_index => |e| {
                try self.walk(e.value, next);
                try self.walk(e.index, next);
            },
            inline .expr_tuple, .expr_array => |e| for (t.list(e.elems)) |elem| try self.walk(elem, next),
            .expr_call => |e| {
                try self.walk(e.callee, next);
                for (t.list(e.args)) |arg| try self.walk(arg, next);
            },
            .expr_struct => |e| {
                for (t.list(e.fields)) |n| {
                    const v = t.as(.expr_struct_field, n);
                    if (v.attrs.len != 0) return error.IsolatedFieldAttribute;
                    try self.walk(v.value, next);
                }
                try self.walk(e.base, next);
            },
            .expr_method => return error.IsolatedMethod,
            .stmt_macro, .expr_macro => return error.IsolatedMacro,
            .expr_closure => return error.IsolatedClosure,
            .stmt_empty, .expr_continue, .lit => {},
            else => return error.IsolatedSyntax,
        }
    }
};

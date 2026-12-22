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

pub const Facts = struct {
    a: A,
    src: *const defs.Source,
    symbols: *const Symbols,
    ts: ty.Types,
    owner: Def = .{ .crate = 0, .index = 0 },
    item: I,
    name: Symbol,
    sig: query.Signature,
    resolutions: std.AutoHashMapUnmanaged(I, defs.Partial) = .empty,

    pub fn init(a: A, src: *const defs.Source, node: I, symbols: *const Symbols, ts: ty.Types) !Facts {
        const t = &src.tree;
        if (t.tag(node) != .item_fn) return error.IsolatedFunction;
        const f = t.as(.item_fn, node);
        if (f.body == .none) return error.IsolatedDeclaration;
        if (f.generics != .none) return error.IsolatedGenerics;
        if (f.flags.is_async or f.flags.is_gen) return error.IsolatedCoroutine;
        if (f.flags.is_extern or f.flags.variadic) return error.IsolatedAbi;
        var facts: Facts = .{
            .a = a,
            .src = src,
            .symbols = symbols,
            .ts = ts,
            .item = node,
            .name = src.tokens.text[@backingInt(f.name)],
            .sig = undefined,
        };
        var scope: Scope = .{ .facts = &facts };
        const args = try a.alloc(ty.Arg, @as(usize, f.params.len) + 1);
        for (t.list(f.params), 0..) |param, i| {
            if (t.tag(param) == .param_self) return error.IsolatedReceiver;
            const p = t.as(.param, param);
            if (p.attrs.len != 0) return error.IsolatedParameterAttribute;
            args[i] = .of(.ty, try facts.readType(p.ty, 0));
            try scope.pattern(p.pat, 0, 0);
        }
        args[f.params.len] = .of(.ty, if (f.ret == .none) .unit else try facts.readType(f.ret, 0));
        facts.sig = .{
            .sig = try ts.make(.{ .sig = .{
                .tys = try ts.list(args),
                .flags = .{ .is_unsafe = f.flags.is_unsafe },
                .abi = .empty,
            } }),
            .has_self = false,
            .regions = 0,
            .constness = if (f.flags.is_const) .const_ else .not,
        };
        try scope.walk(f.body, 0);
        return facts;
    }

    pub fn row(self: *const Facts, def: Def) defs.Row {
        std.debug.assert(def == self.owner);
        return .{ .kind = .fn_, .parent = .none, .name = self.name, .place = place(self.item), .vis = .{ .restricted = self.owner } };
    }

    pub fn children(_: *const Facts, _: Def) []const Def {
        return &.{};
    }

    pub fn sources(self: *const Facts) []const defs.Source {
        return @as(*const [1]defs.Source, @ptrCast(self.src));
    }

    pub fn expansion(_: *const Facts, _: defs.Place) ?ids.Buffer {
        return null;
    }

    pub fn path(self: *const Facts, p: defs.Place) ?defs.Partial {
        return if (p.buffer == buffer) self.resolutions.get(p.node) else null;
    }

    pub fn kind(self: *const Facts, def: Def) defs.Kind {
        return self.row(def).kind;
    }

    pub fn signature(self: *const Facts, def: Def) query.Error!query.Signature {
        if (def != self.owner) return error.Reported;
        return self.sig;
    }

    pub fn visible(self: *const Facts, def: Def, from: Def) bool {
        return def == self.owner and from == self.owner;
    }

    pub fn generics(self: *const Facts, def: Def) query.Error!*const query.Generics {
        if (def != self.owner) return error.Reported;
        return &.{ .parent = null, .start = 0, .own = &.{}, .has_self = false, .late_regions = 0 };
    }

    pub fn predicates(self: *const Facts, def: Def) query.Error![]const ty.Pred {
        if (def != self.owner) return error.Reported;
        return &.{};
    }

    pub fn adt(_: *const Facts, _: Def) !*const query.Adt {
        return error.IsolatedAdt;
    }

    pub fn typeOf(_: *const Facts, _: Def) !ty.Ty {
        return error.IsolatedItemType;
    }

    pub fn written(self: *const Facts, origin: Origin) !ty.Ty {
        if (origin.place.buffer != buffer) return error.IsolatedExpansion;
        return self.readType(origin.place.node, 0);
    }

    fn single(self: *const Facts, node: I) ?Symbol {
        const t = &self.src.tree;
        const p = t.as(.path, node);
        if (p.global == .yes or p.qself != .none or p.segments.len != 1) return null;
        const seg = t.list(p.segments)[0];
        if (t.as(.segment, seg).args != .none) return null;
        return self.src.tokens.text[@backingInt(t.token(seg))];
    }

    fn readType(self: *const Facts, node: I, depth: usize) anyerror!ty.Ty {
        if (depth >= 128) return error.IsolatedDepth;
        const t = &self.src.tree;
        const ts = self.ts;
        switch (t.get(node)) {
            .ty_path => |p| {
                const word = self.single(p.path) orelse return error.IsolatedTypePath;
                const primitive = std.meta.stringToEnum(ty.Prim, self.symbols.get(word)) orelse return error.IsolatedTypePath;
                if (primitive == .never) return error.IsolatedTypePath;
                return .prim(primitive);
            },
            .ty_never => return .never,
            .ty_paren => |p| return self.readType(p.ty, depth + 1),
            .ty_tuple => |p| {
                const args = try self.a.alloc(ty.Arg, p.elems.len);
                for (t.list(p.elems), args) |elem, *arg| arg.* = .of(.ty, try self.readType(elem, depth + 1));
                return ts.make(.{ .tuple = .{ .elems = try ts.list(args) } });
            },
            .ty_ptr => |p| return ts.make(.{ .ptr = .{
                .ty = try self.readType(p.ty, depth + 1),
                .mutability = if (p.mutability == .mut) .mut else .not,
            } }),
            .ty_ref => |p| {
                var region: ty.Region = .re_erased;
                if (p.lifetime.unwrap()) |tok| {
                    const lifetime = self.src.tokens.text[@backingInt(tok)];
                    const known = @import("../symbols.zig").known;
                    if (lifetime == known("'static")) region = .re_static else if (lifetime != known("'_")) return error.IsolatedLifetime;
                }
                return ts.make(.{ .ref = .{
                    .region = region,
                    .ty = try self.readType(p.ty, depth + 1),
                    .mutability = if (p.mutability == .mut) .mut else .not,
                } });
            },
            .ty_slice => |p| return ts.make(.{ .slice = .{ .elem = try self.readType(p.elem, depth + 1) } }),
            .ty_array => |p| {
                if (t.tag(p.len) != .lit) return error.IsolatedArrayLength;
                const tok = @backingInt(t.token(p.len));
                if (self.src.tokens.tags[tok] != .int_lit) return error.IsolatedArrayLength;
                const text = self.symbols.get(self.src.tokens.text[tok]);
                const n = std.fmt.parseInt(u32, text, 0) catch return error.IsolatedArrayLength;
                const len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = n, .w1 = 0, .w2 = 0, .w3 = 0 } });
                return ts.make(.{ .array = .{ .elem = try self.readType(p.elem, depth + 1), .len = len } });
            },
            else => return error.IsolatedType,
        }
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
                else if (name == f.name)
                    .{ .def = f.owner }
                else
                    return error.IsolatedValuePath;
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
            .expr_method => return error.IsolatedMethod,
            .stmt_macro, .expr_macro => return error.IsolatedMacro,
            .expr_closure => return error.IsolatedClosure,
            .stmt_empty, .expr_continue, .lit => {},
            else => return error.IsolatedSyntax,
        }
    }
};

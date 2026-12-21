//! Resolve scoped names to dense local IDs and link structured control flow.
//! Both backwards loan expiry and forward place analysis use those edges.
const std = @import("std");
const parser = @import("../front/parser/mod.zig");
const lexer = @import("../front/lexer.zig");
const resolve = @import("resolve/mod.zig");
const Workspace = @import("workspace/mod.zig").Workspace;
const types = @import("typeck/types.zig");
const Context = @import("typeck/context.zig").TypeContext;
pub const Issue = struct {
    file: u32,
    offset: u32,
    item: u32,
    token: u32,
    kind: S,
    message: S,
    pub fn lessThan(_: void, a: Issue, b: Issue) bool {
        if (a.file != b.file) return a.file < b.file;
        if (a.offset != b.offset) return a.offset < b.offset;
        return a.item < b.item;
    }
};
const A = std.mem.Allocator;
const S = []const u8;
const none = parser.null_node;
const E = A.Error;
const Kind = enum { unknown, value, owned, shared, exclusive, raw, raw_mut };
const State = enum { empty, ready, moved, maybe };
const Local = struct { short_input: bool = false, name: S, shadow: ?u32, mutable: bool, kind: Kind, state: State, last: u32 = 0, previous: u32, loan: ?*Place = null, origin: u32 = none };
// The latest expiry suffices for each access class. A query reads
// ancestor loans and the final subtree, never sibling fields.
const Place = struct {
    parent: ?*Place = null,
    fields: std.StringHashMapUnmanaged(*Place) = .empty,
    exact: [2]u32 = .{ 0, 0 },
    subtree: [2]u32 = .{ 0, 0 },

    fn conflict(p: *Place, index: usize, exclusive: bool) bool {
        const k: usize = @intFromBool(!exclusive);
        if (p.subtree[k] > index) return true;
        var it = p.parent;
        while (it) |ancestor| : (it = ancestor.parent) {
            if (ancestor.exact[k] > index) return true;
        }
        return false;
    }
    fn extend(p: *Place, until: u32, exclusive: bool) void {
        for (0..if (exclusive) @as(usize, 2) else 1) |k| {
            p.exact[k] = @max(p.exact[k], until);
            var it: ?*Place = p;
            while (it) |ancestor| : (it = ancestor.parent) ancestor.subtree[k] = @max(ancestor.subtree[k], until);
        }
    }
};
const Op = enum { read, take, write, shared, exclusive, escape, escape_ref, activate, unknown, split, arm, join, backedge, break_to, continue_to, loop_start, unconditional_loop, diverge };
// A structured graph needs only the enclosing fork index for a jump.
// An edge can both repeat and exit when the next loop test can fail.
const Edge = struct {
    reachable: bool = false,
    exits: bool = false,
    repeats: bool = false,
    target: u32 = 0,
};
const Event = struct { incoming: u32 = 0, edge: Edge = .{}, label: u32 = none, op: Op, id: u32, node: u32 = none, indirect: bool = false, holder: u32 = none, until: u32 = 0, next: u32 = none };
const Change = struct { last_jump: usize = 0, before: State, merged: ?State = null, arms: usize = 0, seen: usize = 0, node: u32 };
const Fork = struct { count: u32, changes: std.AutoHashMapUnmanaged(u32, Change) = .empty, dirty: std.ArrayList(u32) = .empty, arm: usize = 1, incoming: usize, jumps: usize = 0 };
const Body = struct {
    a: A,
    issues: *std.ArrayList(Issue),
    item: u32,
    ws: *const Workspace,
    res: *const resolve.ResolveResult,
    ctx: *const Context,
    scope: resolve.ScopeId,

    ast: *const parser.Ast,
    src: S,
    lex: *const lexer.LexResult,
    tag: []const parser.NodeTag,
    left: []const u32,
    right: []const u32,
    tok: []const u32,
    unsafe_scope: bool,
    returns_ref: bool,
    top: u32 = none,
    temporary: u32 = none,
    names: std.StringHashMapUnmanaged(u32) = .empty,
    locals: std.ArrayList(Local) = .empty,
    events: std.ArrayList(Event) = .empty,
    forks: std.ArrayList(Fork) = .empty,
    fn text(b: *Body, t: u32) S {
        return resolve.tokText(b.src, b.lex, t);
    }
    fn is(b: *Body, t: u32, s: S) bool {
        return std.mem.eql(u8, b.text(t), s);
    }
    fn list(b: *Body, n: u32) []const u32 {
        return b.ast.extra_data.items[b.left[n]..b.right[n]];
    }
    fn count(b: *Body) u32 {
        return @intCast(b.locals.items.len);
    }
    fn pos(b: *Body) u32 {
        return @intCast(b.events.items.len);
    }
    fn diag(b: *Body, n: u32, kind: S, msg: S) E!void {
        try b.issues.append(std.heap.smp_allocator, .{ .file = b.res.items.items(.file_id)[b.item], .offset = b.lex.tokens.items(.start)[b.tok[n]], .item = b.item, .token = b.tok[n], .kind = kind, .message = msg });
    }
    fn named(b: *Body, t: u32) Kind {
        const name = b.text(t);
        for ([_]S{ "String", "Vec", "Box" }) |s| if (std.mem.eql(u8, name, s)) return .owned;
        const sym = b.ws.interner.lookup(name) orelse return .unknown;
        const id = b.res.scopedType(b.scope, sym) orelse return .unknown;
        if (b.res.items.items(.kind)[id] != .struct_def) return .unknown;
        return b.structKind(id);
    }
    fn structKind(b: *Body, id: u32) Kind {
        // Synthetic layout rows have no declaration or trait-impl index.
        if (id == none) return .unknown;
        if (b.ws.interner.lookup("Copy")) |copy| if (b.res.hasItemTraitImpl(id, copy)) return .value;
        const ast = &b.ws.files.items(.ast)[b.res.items.items(.file_id)[id]];
        if (ast.derive_flags.get(b.res.items.items(.ast_node)[id])) |d| if (d.copy) return .value;
        return .owned;
    }
    fn ty(b: *Body, n: u32) Kind {
        if (n == none) return .unknown;
        return switch (b.tag[n]) {
            .ty_ref => if (b.right[n] == 1) .exclusive else .shared,
            .ty_ptr => if (b.is(b.tok[n] + 1, "mut")) .raw_mut else .raw,
            .ty_path => b.named(b.tok[n]),
            else => .unknown,
        };
    }
    fn directReturnType(b: *Body, l: u32) ?types.TypeId {
        if (l == none or b.tag[l] != .expr_path) return null;
        const first = b.left[l];
        if (b.right[l] <= first) return null;
        const last = b.right[l] - 1;
        if (last == first and b.names.contains(b.text(last))) return null;
        const name = b.ws.interner.lookup(b.text(last)) orelse return null;
        const item = b.res.pathItem(b.ws, b.res.items.items(.file_id)[b.item], b.scope, first, last, name, null) orelse return null;
        const sig = b.ctx.fn_sigs.rows[item] orelse return null;
        return sig.ret_ty;
    }
    fn callKind(b: *Body, l: u32) Kind {
        if (l == none or b.tag[l] != .expr_path) return .unknown;
        const t = b.tok[l];
        const end = b.right[l];
        if (end == t + 1) {
            if (b.directReturnType(l)) |ret_ty| return switch (b.ctx.types.items(.tag)[ret_ty]) {
                .string_ty, .vec_ty, .box_ty => .owned,
                .struct_ty => b.structKind(b.ctx.structs.items(.item_id)[b.ctx.types.items(.a)[ret_ty]]),
                .ptr_const => .raw,
                .ptr_mut => .raw_mut,
                else => .unknown,
            };
            return b.named(t);
        }
        if (!b.is(end - 1, "new") and !b.is(end - 1, "from") and !b.is(end - 1, "default")) return .unknown;
        for ([_]S{ "String", "Vec", "Box" }) |name| if (b.is(t, name)) return .owned;
        const sym = b.ws.interner.lookup(b.text(t)) orelse return .unknown;
        const owner = b.res.scopedType(b.scope, sym) orelse return .unknown;
        const method = b.ws.interner.lookup(b.text(end - 1)) orelse return .unknown;
        const item = b.res.lookupItemMethod(owner, method) orelse return .unknown;
        const sig = b.ctx.fn_sigs.rows[item] orelse return .unknown;
        return if (sig.ret_ty == b.ctx.item_to_type.get(owner)) b.named(t) else .unknown;
    }
    fn infer(b: *Body, n: u32) Kind {
        if (n == none) return .unknown;
        const t = b.tok[n];
        const l = b.left[n];
        return switch (b.tag[n]) {
            .expr_path => if (b.names.get(b.text(t))) |id| b.locals.items[id].kind else b.named(t),
            .expr_struct_lit => b.named(t),
            .expr_call => b.callKind(l),
            .expr_method_call => if (b.is(t, "to_string")) .owned else .unknown,
            .expr_macro_call => if (b.is(t, "vec") or b.is(t, "format")) .owned else .unknown,
            .expr_cast => b.ty(b.right[n]),
            .expr_paren => b.infer(l),
            .expr_unary => if (b.is(t, "&")) (if (b.right[n] == 1) .exclusive else .shared) else .unknown,
            .expr_literal => .value,
            else => .unknown,
        };
    }
    // Signature registration erases regions. Recover the lifetime predicates
    // from the two headers that scope this method, never from sibling bodies.
    fn staticRegions(b: *Body, node: u32, body: u32) E!std.StringHashMapUnmanaged(void) {
        const Bound = struct { longer: S, shorter: S };
        var bounds: std.ArrayList(Bound) = .empty;
        const tags = b.lex.tokens.items(.tag);
        for ([_]u32{ b.res.items.items(.impl_node)[b.item], node }) |owner| {
            if (owner == none) continue;
            var i = b.tok[owner] + 1;
            const end = if (owner == node) b.tok[body] else b.tok[node];
            while (i + 2 < end) : (i += 1) {
                if (tags[i] == .l_brace) break;
                if (tags[i] != .lifetime or tags[i + 1] != .colon) continue;
                const longer = b.text(i);
                i += 2;
                while (i < end and tags[i] == .lifetime) {
                    try bounds.append(b.a, .{ .longer = longer, .shorter = b.text(i) });
                    if (i + 1 >= end or tags[i + 1] != .plus) break;
                    i += 2;
                }
            }
        }
        var regions: std.StringHashMapUnmanaged(void) = .empty;
        try regions.put(b.a, "'static", {});
        while (true) {
            const n = regions.count();
            for (bounds.items) |edge| {
                if (regions.contains(edge.shorter)) try regions.put(b.a, edge.longer, {});
            }
            if (regions.count() == n) return regions;
        }
    }
    fn bind(b: *Body, n: u32, k: Kind, init: bool) E!void {
        if (n == none) return;
        switch (b.tag[n]) {
            .pat_ident, .pat_path => {
                const name = b.text(b.tok[n]);
                if (b.tag[n] == .pat_path and b.right[n] != b.left[n] + 1) return;
                const entry = try b.names.getOrPut(b.a, name);
                const prev = if (entry.found_existing) entry.value_ptr.* else null;
                entry.value_ptr.* = b.count();
                try b.locals.append(b.a, .{ .previous = b.top, .name = name, .shadow = prev, .mutable = b.tag[n] == .pat_ident and b.right[n] & 1 != 0, .kind = k, .state = if (init) .ready else .empty });
                b.top = entry.value_ptr.*;
            },
            .pat_tuple, .pat_slice, .pat_struct, .pat_tuple_struct => for (b.list(n)) |child| try b.bind(child, .unknown, init),
            .pat_ref, .pat_field, .pat_or => try b.bind(b.left[n], .unknown, true),
            else => {},
        }
    }
    fn restore(b: *Body, start: u32) void {
        while (b.top != start) {
            const v = b.locals.items[b.top];
            b.top = v.previous;
            const slot = b.names.getPtr(v.name).?;
            if (v.shadow) |prev| slot.* = prev else _ = b.names.remove(v.name);
        }
    }
    fn access(b: *Body, node: u32, op: Op) E!bool {
        var n = node;
        var indirect = false;
        while (n != none) switch (b.tag[n]) {
            .expr_field, .expr_paren => n = b.left[n],
            .expr_unary => {
                if (!b.is(b.tok[n], "*")) return false;
                indirect = true;
                n = b.left[n];
            },
            .expr_path, .expr_struct_field => {
                if (b.tag[n] == .expr_path and b.right[n] != b.left[n] + 1) return false;
                const id = b.names.get(b.text(b.tok[n])) orelse return false;
                const k = b.locals.items[id].kind;
                if (indirect and !b.unsafe_scope and (k == .raw or k == .raw_mut)) try b.diag(node, "unsafe_deref", "dereferencing a raw pointer requires unsafe");
                try b.events.append(b.a, .{ .op = op, .id = id, .node = node, .indirect = indirect, .next = b.temporary });
                if (op == .shared or op == .exclusive) b.temporary = b.pos() - 1;
                return true;
            },
            else => return false,
        };
        return false;
    }
    fn marker(b: *Body, op: Op) E!void {
        try b.events.append(b.a, .{ .op = op, .id = b.count() });
    }
    fn arguments(b: *Body, node: u32, first: u32, end: u32) E!void {
        var j = first;
        while (j + 1 < end) : (j += 1) {
            if ((j == first or b.is(j - 1, ",")) and (b.is(j + 1, ",") or b.is(j + 1, ")"))) {
                if (b.names.get(b.text(j))) |id| try b.events.append(b.a, .{ .id = id, .node = node, .op = .read });
            }
        }
    }
    // The parser consumes a label immediately before the block or loop token.
    fn labelBefore(b: *Body, t: u32) u32 {
        return if (t >= 2 and b.is(t - 1, ":") and b.lex.tokens.items(.tag)[t - 2] == .lifetime) t - 2 else none;
    }
    fn walk(b: *Body, n: u32, requested: Op) E!void {
        if (n == none) return;
        // Borrowing a value expression materializes a temporary. Its operands
        // are evaluated by value, even when the tail is itself a place.
        const op: Op = switch (requested) {
            .exclusive, .shared => switch (b.tag[n]) {
                .expr_path, .expr_field, .expr_paren, .expr_unary, .expr_index => requested,
                else => .take,
            },
            else => requested,
        };
        const l = b.left[n];
        const r = b.right[n];
        const t = b.tok[n];
        const start = b.top;
        switch (b.tag[n]) {
            .expr_block => {
                defer b.restore(start);
                const label = b.labelBefore(t);
                if (label != none) try b.events.append(b.a, .{ .op = .split, .id = b.count(), .label = label });
                const stmts = b.list(n);
                for (stmts, 0..) |s, i| try b.walk(s, if (i + 1 == stmts.len) op else .read);
                if (label != none) try b.marker(.join);
            },
            .stmt_expr, .expr_paren, .expr_try_block, .expr_const_block => try b.walk(l, op),
            .stmt_expr_semi, .expr_await, .expr_try, .expr_cast => try b.walk(l, .take),
            .expr_break => {
                try b.walk(l, .take);
                const label = if (b.lex.tokens.items(.tag)[t + 1] == .lifetime) t + 1 else none;
                try b.events.append(b.a, .{ .op = .break_to, .id = b.count(), .label = label });
            },
            .expr_continue => try b.events.append(b.a, .{ .op = .continue_to, .id = b.count(), .label = l }),
            .stmt_item => {
                // The parser recovers a call spelled with the reserved word
                // "use" as a use tree. Preserve its local reads during recovery.
                if (l != none and b.tag[l] == .item_use and b.is(t + 1, "(")) try b.arguments(n, t + 2, b.right[l]);
            },
            .expr_macro_call => {
                // Assembly output operands initialize otherwise uninitialized locals.
                var j = t;
                while (j < r and !b.is(j, "!")) j += 1;
                if (j > t and j + 1 < r) {
                    for ([_]S{ "panic", "unreachable", "todo", "unimplemented" }) |name| if (b.is(j - 1, name)) {
                        try b.arguments(n, j + 2, r);
                        return b.marker(.diverge);
                    };
                    for ([_]S{ "println", "print", "eprintln", "eprint", "format", "format_args", "assert", "assert_eq", "assert_ne", "dbg" }) |name| if (b.is(j - 1, name)) return b.arguments(n, j + 2, r);
                }
                const reads_only = std.StaticStringMap(void).initComptime(.{
                    .{"vec"},    .{"matches"},   .{"write"},   .{"writeln"},     .{"debug_assert"},  .{"debug_assert_eq"}, .{"debug_assert_ne"},
                    .{"concat"}, .{"stringify"}, .{"include"}, .{"include_str"}, .{"include_bytes"}, .{"env"},             .{"option_env"},
                    .{"cfg"},    .{"line"},      .{"column"},  .{"file"},        .{"module_path"},   .{"thread_local"},    .{"asm"},
                });
                if (j > t and !reads_only.has(b.text(j - 1))) {
                    // Nobody expanded this macro, so it may assign or replace
                    // every local it names. Claim nothing about them after it.
                    for (j + 1..r) |k| if (b.lex.tokens.items(.tag)[k] == .ident) {
                        if (b.names.get(b.text(@intCast(k)))) |id| try b.events.append(b.a, .{ .id = id, .op = .unknown, .node = n });
                    };
                }
                if (j > t and b.is(j - 1, "asm")) {
                    while (j < r) : (j += 1) {
                        if (j < t + 4) continue;
                        if (b.is(j - 1, "=>") or (b.is(j - 1, ")") and (b.is(j - 4, "out") or b.is(j - 4, "lateout")))) {
                            if (b.names.get(b.text(j))) |id| try b.events.append(b.a, .{ .id = id, .op = .write, .node = n });
                        }
                    }
                }
            },
            .expr_return => {
                try b.walk(l, if (b.returns_ref or (l != none and b.tag[l] == .expr_unary and b.is(b.tok[l], "&"))) .escape else .take);
                try b.marker(.diverge);
            },
            .expr_unsafe_block => {
                const old = b.unsafe_scope;
                b.unsafe_scope = true;
                defer b.unsafe_scope = old;
                try b.walk(l, op);
            },
            .stmt_let => {
                const info = b.ast.letInfo(n);
                const k = if (info.ty != none) b.ty(info.ty) else b.infer(r);
                const simple = info.pat != none and (b.tag[info.pat] == .pat_ident or b.tag[info.pat] == .pat_path);
                const at = b.pos();
                try b.walk(r, if (simple) .take else .read);
                if (info.else_block != none) {
                    try b.marker(.split);
                    try b.walk(info.else_block, .read);
                    try b.marker(.arm);
                    try b.marker(.join);
                }
                const id = b.count();
                try b.bind(info.pat, k, r != none);
                if (simple and b.count() > id and b.pos() > at and (k == .shared or k == .exclusive)) {
                    const last = &b.events.items[b.pos() - 1];
                    if (last.op == .exclusive or last.op == .shared or (last.op == .take and b.tag[r] == .expr_path)) last.holder = id;
                }
            },
            .expr_assign => {
                try b.walk(r, .take);
                try b.walk(l, .write);
            },
            .expr_path, .expr_field, .expr_unary => {
                if (try b.access(n, op)) return;
                if (b.tag[n] == .expr_path) return;
                if (b.tag[n] == .expr_unary and b.is(t, "&")) {
                    try b.walk(l, if (b.is(t + 1, "raw")) .read else if (op == .escape) .escape_ref else if (r == 1) .exclusive else .shared);
                } else try b.walk(l, .read);
            },
            .expr_call, .expr_method_call => {
                const method = b.tag[n] == .expr_method_call;
                try b.walk(l, .read);
                const pending = b.temporary;
                for (b.ast.callArgs(n)) |arg| try b.walk(arg, .take);
                if (method and (b.is(t, "push") or b.is(t, "clear") or b.is(t, "insert") or b.is(t, "pop") or b.is(t, "push_str"))) _ = try b.access(l, .activate);
                while (b.temporary != pending) {
                    const ev = &b.events.items[b.temporary];
                    ev.until = b.pos();
                    b.temporary = ev.next;
                }
                if (!method and b.directReturnType(l) == types.TY_NEVER)
                    try b.marker(.diverge);
            },
            .expr_tuple, .expr_array, .expr_struct_lit => for (b.list(n)) |child| try b.walk(child, if (op == .write) .write else .take),
            .expr_struct_field => if (r != none) {
                try b.walk(r, .take);
            } else {
                _ = try b.access(n, .take);
            },
            .expr_range, .expr_binary, .expr_index, .expr_array_repeat => {
                try b.walk(l, .read);
                try b.walk(r, .read);
            },
            .expr_if, .expr_match => {
                defer b.restore(start);
                const parts = b.list(n);
                try b.walk(parts[0], .read);
                try b.marker(.split);
                for (parts[1..], 0..) |arm, i| {
                    if (i > 0) {
                        // Bindings of an `if let` condition end before `else`.
                        b.restore(start);
                        try b.marker(.arm);
                    }
                    try b.walk(arm, op);
                }
                try b.marker(.join);
            },
            .expr_match_arm => {
                defer b.restore(start);
                try b.bind(l, .unknown, true);
                if (b.ast.match_arm_guards.get(n)) |g| try b.walk(g, .read);
                try b.walk(r, op);
            },
            .expr_let_cond => {
                try b.walk(r, .read);
                try b.bind(l, .unknown, true);
            },
            .expr_loop, .expr_while, .expr_for => {
                defer b.restore(start);
                if (b.tag[n] == .expr_for) try b.walk(b.list(n)[1], .take);
                try b.events.append(b.a, .{ .op = if (b.tag[n] == .expr_loop) .unconditional_loop else .loop_start, .id = b.count(), .label = b.labelBefore(t) });
                if (b.tag[n] == .expr_for) try b.bind(b.list(n)[0], .unknown, true);
                if (b.tag[n] == .expr_while) try b.walk(l, .read);
                try b.walk(switch (b.tag[n]) {
                    .expr_loop => l,
                    .expr_for => b.list(n)[2],
                    else => r,
                }, .read);
                try b.marker(.backedge);
            },
            else => {},
        }
    }
    fn merge(x: State, y: State) State {
        if (x == y) return x;
        if (x == .moved or y == .moved) return .moved;
        return .maybe;
    }
    // Only journal bindings that actually change in this arm.
    fn set(b: *Body, id: u32, state: State, node: u32) E!void {
        const v = &b.locals.items[id];
        if (v.state == state) return;
        if (b.forks.items.len != 0) {
            const f = &b.forks.items[b.forks.items.len - 1];
            if (id < f.count) {
                const entry = try f.changes.getOrPut(b.a, id);
                const c = entry.value_ptr;
                if (!entry.found_existing) c.* = .{ .before = v.state, .node = node };
                if (c.seen != f.arm) {
                    try f.dirty.append(b.a, id);
                    c.seen = f.arm;
                }
            }
        }
        v.state = state;
    }
    // Resolve destinations once. Each opening marker stores the number of
    // reachable edges to its join, including exits from nested scopes.
    fn linkFlow(b: *Body) E!void {
        var stack: std.ArrayList(*Event) = .empty;
        var reachable = true;
        for (b.events.items) |*e| {
            e.edge.reachable = reachable;
            switch (e.op) {
                .split, .loop_start, .unconditional_loop => {
                    // Conditional loops may execute zero iterations.
                    e.incoming = @intFromBool(reachable and e.op == .loop_start);
                    try stack.append(b.a, e);
                },
                .arm, .join, .backedge => {
                    const entry = stack.items[stack.items.len - 1];
                    e.edge.repeats = reachable and e.op == .backedge;
                    e.edge.exits = reachable and entry.op != .unconditional_loop;
                    if (e.edge.exits) entry.incoming += 1;
                    if (e.op == .arm) {
                        reachable = entry.edge.reachable;
                    } else {
                        _ = stack.pop();
                        reachable = entry.incoming != 0;
                    }
                },
                .break_to, .continue_to => {
                    if (!reachable) continue;
                    reachable = false;
                    var k = stack.items.len;
                    while (k != 0) {
                        k -= 1;
                        const entry = stack.items[k];
                        if (e.label == none) {
                            if (entry.op == .split) continue;
                        } else if (entry.label == none or !b.is(entry.label, b.text(e.label))) continue;
                        e.edge.target = @intCast(k);
                        e.edge.repeats = e.op == .continue_to;
                        e.edge.exits = e.op == .break_to or entry.op == .loop_start;
                        if (e.edge.exits) entry.incoming += 1;
                        break;
                    }
                },
                .diverge => reachable = false,
                .read, .take, .write, .shared, .exclusive, .escape, .escape_ref, .activate, .unknown => {},
            }
        }
    }
    // Visit outer journals first to recover each binding's state on entry.
    fn recordJump(b: *Body, edge: Edge) E!void {
        if (!edge.exits and !edge.repeats) return;
        const k = edge.target;
        const target = &b.forks.items[k];
        target.jumps += 1;
        for (b.forks.items[k..]) |*frame| for (frame.dirty.items) |id| {
            if (id >= target.count) continue;
            const row = try target.changes.getOrPut(b.a, id);
            const c = row.value_ptr;
            if (!row.found_existing) {
                const change = frame.changes.get(id).?;
                c.* = .{ .before = change.before, .node = change.node };
            }
            if (c.last_jump == target.jumps) continue;
            c.last_jump = target.jumps;
            const state = b.locals.items[id].state;
            if (edge.repeats and state == .moved)
                try b.diag(c.node, "move_in_loop", "value moved on a previous loop iteration");
            if (!edge.exits) continue;
            c.merged = if (c.merged) |x| merge(x, state) else state;
            c.arms += 1;
        };
    }
    fn finish(b: *Body, e: Event) E!void {
        const f = &b.forks.items[b.forks.items.len - 1];
        for (f.dirty.items) |id| {
            const c = f.changes.getPtr(id).?;
            const v = &b.locals.items[id];
            if (e.edge.repeats and v.state == .moved)
                try b.diag(c.node, "move_in_loop", "value moved on a previous loop iteration");
            if (e.edge.exits) {
                c.merged = if (c.merged) |x| merge(x, v.state) else v.state;
                c.arms += 1;
            }
            v.state = c.before;
        }
        if (e.op == .arm) {
            f.arm += 1;
            f.dirty.clearRetainingCapacity();
            return;
        }
        var done = b.forks.pop().?;
        var it = done.changes.iterator();
        while (it.next()) |entry| {
            const c = entry.value_ptr;
            var state = c.merged orelse continue;
            if (c.arms < done.incoming) state = merge(state, c.before);
            try b.set(entry.key_ptr.*, state, c.node);
        }
    }
    fn projection(b: *Body, root: *Place, node: u32) E!*Place {
        if (b.tag[node] == .expr_paren) return b.projection(root, b.left[node]);
        if (b.tag[node] != .expr_field) return root;
        const base = try b.projection(root, b.left[node]);
        const entry = try base.fields.getOrPut(b.a, b.text(b.tok[node]));
        if (!entry.found_existing) {
            const child = try b.a.create(Place);
            child.* = .{ .parent = base };
            entry.value_ptr.* = child;
        }
        return entry.value_ptr.*;
    }
    fn run(b: *Body) E!void {
        try b.linkFlow();
        var i = b.pos();
        while (i > 0) {
            i -= 1;
            const e = b.events.items[i];
            if (e.node == none or !e.edge.reachable or e.op == .unknown) continue;
            const v = &b.locals.items[e.id];
            v.last = @max(v.last, i);
            if (e.holder != none and e.op == .take) v.last = @max(v.last, b.locals.items[e.holder].last);
        }
        for (b.events.items, 0..) |*e, index| {
            if (e.node == none) {
                switch (e.op) {
                    .split, .loop_start, .unconditional_loop => try b.forks.append(b.a, .{ .count = e.id, .incoming = e.incoming }),
                    .break_to, .continue_to => try b.recordJump(e.edge),
                    .diverge => {},
                    .arm, .join, .backedge => try b.finish(e.*),
                    else => unreachable,
                }
                continue;
            }
            if (!e.edge.reachable) continue;
            const v = &b.locals.items[e.id];
            const n = e.node;
            if (e.op == .unknown) {
                try b.set(e.id, .ready, n);
                continue;
            }
            const whole = b.tag[n] == .expr_path or b.tag[n] == .expr_struct_field or b.tag[n] == .expr_macro_call;
            const moving = whole and e.op == .take and v.kind == .owned;
            const writing = e.op == .write or e.op == .exclusive;
            const through = e.indirect or (!whole and (v.kind == .shared or v.kind == .exclusive));
            if (e.op != .write or !whole) switch (v.state) {
                .moved => try b.diag(n, "use_after_move", "use of a moved value"),
                .empty, .maybe => try b.diag(n, "uninitialized", "binding is not initialized on every path"),
                .ready => {},
            };
            if (writing and (whole or v.kind != .unknown)) {
                if (through) {
                    if (v.kind == .shared or v.kind == .raw) try b.diag(n, "shared_write", "cannot write through a shared reference or const pointer");
                } else if (!v.mutable and !(v.state == .empty and e.op == .write)) {
                    try b.diag(n, if (e.op == .write) "immutable_assignment" else "immutable_borrow", "binding must be declared mut");
                }
            }
            if ((e.op == .escape_ref and !through and (whole or v.kind != .unknown)) or (e.op == .escape and v.origin != none and whole))
                try b.diag(n, "dangling_reference", "cannot return a reference to a local binding");
            if (e.op == .escape and whole and v.short_input)
                try b.diag(n, "lifetime_outlives", "returned input reference must outlive 'static");
            const borrow = e.op == .shared or e.op == .exclusive;
            if (e.holder != none) {
                const h = &b.locals.items[e.holder];
                if (!borrow and whole) h.short_input = v.short_input;
                h.origin = if (borrow) e.id else v.origin;
                if (borrow) e.until = h.last + 1;
            }
            const live = borrow and e.until > index + 1;
            if (live and v.loan == null) {
                const root = try b.a.create(Place);
                root.* = .{};
                v.loan = root;
            }
            if (v.loan) |root| {
                if (live or root.subtree[0] > index) {
                    const p = try b.projection(root, n);
                    if (p.conflict(index, writing or moving or e.op == .activate)) {
                        if (moving) try b.diag(n, "move_while_borrowed", "cannot move while borrowed") else try b.diag(n, "borrow_conflict", "conflicting access to a live borrow");
                    }
                    if (live) p.extend(e.until, e.op == .exclusive);
                }
            }
            if (moving) try b.set(e.id, .moved, n);
            if (e.op == .write and whole) try b.set(e.id, .ready, n);
        }
    }
};
pub fn check(ws: *const Workspace, res: *const resolve.ResolveResult, ctx: *const Context, ids: []const u32, arena: *std.heap.ArenaAllocator, issues: *std.ArrayList(Issue)) E!void {
    for (ids) |id| {
        const sig = ctx.fn_sigs.rows[id].?;
        const fi = res.items.items(.file_id)[id];
        const ast = &ws.files.items(.ast)[fi];
        const node = res.items.items(.ast_node)[id];
        const info = ast.fnInfo(node);
        if (info.body == none) continue;
        _ = arena.reset(.retain_capacity);

        var b = Body{
            .a = arena.allocator(),
            .issues = issues,
            .item = @intCast(id),
            .ws = ws,
            .res = res,
            .ctx = ctx,
            .scope = res.items.items(.scope)[id],

            .ast = ast,
            .src = ws.files.items(.src)[fi],
            .lex = &ws.files.items(.lexed)[fi],
            .tag = ast.nodes.items(.tag),
            .left = ast.nodes.items(.lhs),
            .right = ast.nodes.items(.rhs),
            .tok = ast.nodes.items(.main_tok),
            .unsafe_scope = false,
            .returns_ref = false,
        };
        var t = b.tok[node];
        while (t > 0) {
            t -= 1;
            if (b.is(t, "unsafe")) {
                b.unsafe_scope = true;
                break;
            }
            if (!b.is(t, "extern") and !b.is(t, "async") and !std.mem.startsWith(u8, b.text(t), "\"")) break;
        }
        b.returns_ref = info.ret_ty != none and b.tag[info.ret_ty] == .ty_ref;
        const regions = if (b.returns_ref and b.is(b.tok[info.ret_ty] + 1, "'static"))
            try b.staticRegions(node, info.body)
        else
            null;
        for (info.params, 0..) |p, j| {
            if (j >= sig.param_len) break;
            const param = ctx.fn_params.items[sig.param_start + j];
            const k = switch (ctx.types.items(.tag)[param.ty]) {
                .prim => Kind.value,
                .string_ty, .vec_ty, .box_ty => Kind.owned,
                else => b.ty(b.right[p]),
            };
            const first = b.count();
            try b.bind(b.left[p], k, true);
            if (regions) |known| {
                const ty = b.right[p];
                const pat = b.left[p];
                if (b.count() == first or ty == none or b.tag[ty] != .ty_ref or !b.is(b.tok[ty], "&")) continue;
                if (b.tag[pat] != .pat_ident and b.tag[pat] != .pat_path) continue;
                b.locals.items[first].short_input = !known.contains(b.text(b.tok[ty] + 1));
            }
        }
        try b.walk(info.body, if (b.returns_ref) .escape else .take);
        try b.run();
    }
}

test "borrowck temporary places and definite assignment at labeled exits" {
    const a = std.testing.allocator;
    const cases = [_]struct { src: S, uninitialized: bool = false }{
        .{ .src = "fn f(x:i32){ let r=&mut { x }; drop(x); drop(r); }" },
        .{ .src = "fn f(b:bool){ let x:i32; if b { loop {} } else { x=1; } drop(x); }" },
        .{ .src = "fn f(b:bool){ let mut x; 'l: { loop { x=1; if b { return; } break 'l; } } drop(x); }" },
        .{ .src = "fn f(b:bool){ let mut x; 'l: loop { for i in 0..3 { x=i; if b { break 'l; } } } drop(x); }" },
        .{ .src = "fn f(i:i32){ let c; let d=syn::parenthesized!(c in i); drop(c); drop(d); }" },
        .{ .src = "fn f(b:bool,i:i32){ let c; if b { fill!(c in i); } drop(c); }", .uninitialized = true },
        .{ .src = "fn f(i:i32){ let c:i32; let d:i32; fill!(c in i); drop(d); }", .uninitialized = true },
        .{ .src = "fn f(b:bool){ let mut x; 'l: { loop { if b { break 'l; } x=1; break 'l; } } drop(x); }", .uninitialized = true },
        .{ .src = "fn f(b:bool){ let mut x; loop { if b { x=1; break; } break; } drop(x); }", .uninitialized = true },
    };
    for (cases) |case| {
        errdefer std.debug.print("while checking {s}\n", .{case.src});
        var ws = try Workspace.loadFromSource(a, "example", case.src);
        defer ws.deinit(a);
        try std.testing.expectEqual(0, ws.totalParseErrors());
        var res = try resolve.resolveWorkspace(a, &ws);
        defer res.deinit(a);
        var ctx = try @import("typeck/check.zig").checkWorkspace(a, &ws, &res);
        defer ctx.deinit(a);
        try std.testing.expectEqual(@as(usize, @intFromBool(case.uninitialized)), ctx.error_count);
        if (case.uninitialized) try std.testing.expectEqualStrings("uninitialized", ctx.diagnostics.items[0].kind);
    }
}
